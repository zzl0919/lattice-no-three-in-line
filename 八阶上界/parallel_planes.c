/* Exhaustive compatibility test for prescribed parallel 15-point slices.
   Catalog bit (x+8*y) represents the lattice site (x,y). Requires GCC or Clang. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
/* The minimal 64-bit Windows clang distributed with Lean ships no stdio.h. */
typedef struct FILE FILE;
extern FILE *fopen(const char *, const char *);
extern unsigned long long fread(void *, unsigned long long, unsigned long long, FILE *);
extern int fclose(FILE *);
extern int printf(const char *, ...);
extern int atoi(const char *);
extern void exit(int);
#endif

typedef unsigned long long Mask;
typedef unsigned char Byte;
_Static_assert(sizeof(Mask) == 8, "64-bit masks required");
enum { Boards=79968, Orbits=10015, RowStates=36, IndexSize=64*RowStates*RowStates };
static Mask catalog[Boards], representatives[Orbits], indexed[28*Boards];
static int start[IndexSize+1], cursor[IndexSize+1];
static Byte state_id[256], state_count[256], allowed_states[256][RowStates];
static Byte population[256], two_row_cap[65536];
static Mask projected[8][8][8][64][64], initial[2][8][256], selected[8];
static int height[8], count;
static Mask completions[9];

static int first(Mask mask) { return __builtin_ctzll(mask); }
static int key(int r, int s, int a, int b) {
    return ((8*r+s)*RowStates+a)*RowStates+b;
}
static void fail(const char *reason) { printf("error: %s\n",reason); exit(2); }
static void load(const char *file, Mask *destination, int amount) {
    FILE *stream=fopen(file,"rb");
    if (!stream || fread(destination,8,amount,stream)!=(unsigned)amount) fail(file);
    fclose(stream);
}
static void build_index(void) {
    int next=0;
    for (int m=1;m<256;m++) {
        population[m]=__builtin_popcount((unsigned)m);
        if (population[m]<=2) state_id[m]=next++;
    }
    for (int m=0;m<256;m++)
        for (int s=m;s;s=(s-1)&m)
            if (population[s]<=2)
                allowed_states[m][state_count[m]++]=state_id[s];
    for (int m=0;m<65536;m++) {
        int a=population[m&255], b=population[m>>8];
        two_row_cap[m]=(a<2?a:2)+(b<2?b:2);
    }
    /* Index all boards by their exact contents on every pair of rows. */
    for (int pass=0;pass<2;pass++) {
        if (pass==1)
            for (int i=0;i<IndexSize;i++) {
                start[i+1]+=start[i];
                cursor[i]=start[i];
            }
        for (int r=0;r<8;r++) for (int s=r+1;s<8;s++)
            for (int i=0;i<Boards;i++) {
                Mask m=catalog[i];
                int k=key(r,s,state_id[(Byte)(m>>(8*r))],state_id[(Byte)(m>>(8*s))]);
                if (pass==0) start[k+1]++;
                else indexed[cursor[k]++]=m;
            }
    }
}
static void build_projections(void) {
    for (int u=0;u<8;u++) for (int v=0;v<8;v++) for (int w=0;w<8;w++) {
        if (u==v || u==w || v==w) continue;
        for (int a=0;a<64;a++) for (int b=0;b<64;b++) {
            /* Intersect the ordinary straight line through (a,u),(b,v) with z=w. */
            int d=v-u, x=(w-u)*(b%8-a%8), y=(w-u)*(b/8-a/8);
            if (x%d || y%d) continue;
            x=x/d+a%8; y=y/d+a/8;
            if ((unsigned)x<8 && (unsigned)y<8)
                projected[u][v][w][a][b]=1ULL<<(x+8*y);
        }
    }
}
static Mask exclusions(int u, Mask left, int v, Mask right, int dest) {
    Mask blocked=0;
    for (Mask a=left;a;a&=a-1) {
        Mask *row=projected[u][v][dest][first(a)];
        for (Mask b=right;b;b&=b-1) blocked|=row[first(b)];
    }
    return blocked;
}
static void build_initial(Mask anchor) {
    /* Tables collect exclusions from the first two planes into planes 3 and 4. */
    for (int d=0;d<2;d++) for (int row=0;row<8;row++) {
        Mask one[8];
        for (int x=0;x<8;x++)
            one[x]=exclusions(height[0],anchor,height[1],1ULL<<(row*8+x),height[d+2]);
        for (int s=1;s<256;s++)
            initial[d][row][s]=initial[d][row][s&(s-1)]|one[first(s)];
    }
}
static Mask initial_mask(int d, Mask m) {
    Mask out=0;
    for (int row=0;row<8;row++,m>>=8) out|=initial[d][row][(Byte)m];
    return out;
}
static int row_capacity(Mask m) {
    int n=0;
    for (int i=0;i<4;i++,m>>=16) n+=two_row_cap[(unsigned short)m];
    return n;
}
static Mask transpose(Mask m) {
    Mask t=(m^(m>>7))&0x00AA00AA00AA00AAULL; m^=t^(t<<7);
    t=(m^(m>>14))&0x0000CCCC0000CCCCULL; m^=t^(t<<14);
    t=(m^(m>>28))&0x00000000F0F0F0F0ULL; return m^t^(t<<28);
}
static int enough(Mask available) {
    return row_capacity(available)>=15 && row_capacity(transpose(available))>=15;
}
static void select_rows(Mask m,int *r,int *s) {
    int ca=99,cb=99;
    *r=*s=0;
    for (int j=0;j<8;j++) {
        int n=population[(Byte)(m>>(8*j))];
        if (n<ca) {cb=ca; *s=*r; ca=n; *r=j;}
        else if (n<cb) {cb=n; *s=j;}
    }
    if (*s<*r) {int t=*s; *s=*r; *r=t;}
}
static int priority[8];
static char placements[6][9];
static int ap_mode;
static Mask known[9][8];
static void set_order(const char *order) {
  for(int i=0;i<8;i++){priority[i]=order[i]-'0';height[i]=priority[i];}
}
static Mask survivors[9], visited[9];
static int bound=117, needed;
static void evaluate(int depth);

static void extend(int depth, Mask blocked, Mask fourth_initial) {
    /* At depth 2 or 3 the mask for pair [0,1] was tabulated in advance. */
    if (!ap_mode) for (int i=0;i<depth;i++) for (int j=i+1;j<depth;j++) {
        if (depth<=3 && i==0 && j==1) continue;
        blocked |= exclusions(height[i],selected[i],height[j],selected[j],height[depth]);
    }
    Mask available=~blocked;
    if (!enough(available)) return;
    int r,s;
    select_rows(available,&r,&s);
    Byte a=(Byte)(available>>(8*r)), b=(Byte)(available>>(8*s));
    for (int i=0;i<state_count[a];i++) for (int j=0;j<state_count[b];j++) {
        int k=key(r,s,allowed_states[a][i],allowed_states[b][j]);
        for (int t=start[k];t<start[k+1];t++) {
            Mask board=indexed[t];
            if (board&blocked) continue;
            selected[depth]=board;
            if (ap_mode) {
                if (depth==2) {
                    /* Translate and dilate one normalized triple into each placement. */
                    for (int j=0;j<6;j++) { set_order(placements[j]); evaluate(3); }
                    set_order(placements[0]);
                } else evaluate(depth+1);
                continue;
            }
            completions[depth+1]++;
            if (depth+1==count) {
                printf("WITNESS");
                for (int z=0;z<count;z++) printf(" %d=%llu",height[z],selected[z]);
                printf("\n");
                exit(1);
            }
            extend(depth+1,depth==2?fourth_initial:0,0);
        }
    }
}
static void evaluate(int depth) {
    visited[depth]++;
    int used=0,cap[8]={0},total=120,count15=0;
    Mask excluded[8];
    for(int i=0;i<depth;i++)used|=1<<height[i];
    for(int k=0;k<8;k++) {
        int z=priority[k];
        if(used & (1<<z))continue;
        /* At later depths the older forbidden pairs were computed by the parent. */
        Mask dead=depth==3?0:known[depth-1][z];
        for(int i=0;i<depth-1;i++)for(int j=(depth==3?i+1:depth-1);j<depth;j++)
          dead|=exclusions(height[i],selected[i],height[j],selected[j],z);
        excluded[z]=dead;known[depth][z]=dead;
        int row=row_capacity(~dead),col=row_capacity(transpose(~dead));
        int limit=row<col?row:col;
        cap[z]=limit<15?limit:15;
        count15+=cap[z]==15;
        total-=15-cap[z];
        if(total<bound)return;
    }
    survivors[depth]++;
    if(depth==needed) {
        printf("unresolved upper=%d",total);
        for(int j=0;j<depth;j++)printf(" %d=%llu",height[j],selected[j]);
        printf("\n");exit(1);
    }
    /* A configuration with the target has at least target-112 full 15-point
       levels. Every possible next one is included in the following branches. */
    if (depth+count15<needed) return;
    for(int k=0;k<8;k++) {
        int z=priority[k];
        if(cap[z]!=15)continue;
        height[depth]=z;
        extend(depth,excluded[z],0);
    }
}

int main(int argc,char **argv) {
    if (argc!=6 && argc!=7) fail("catalog.bin representatives.bin height_order start end [target]");
    ap_mode=argc==7;
    const char *order=argv[3];
    if(ap_mode) {
        bound=atoi(argv[6]); needed=bound-112;
        if(bound!=117) fail("AP pruning mode supports target 117");
        /* The caller supplies all six AP placements up to z reflection, each
           as a full permutation giving the triple followed by a visiting order. */
        for(int j=0;j<6;j++){
            for(int i=0;i<8;i++){
                if(!*order) fail("incomplete AP placements");
                placements[j][i]=*order++;
            }
            if(j<5 && *order++!=',') fail("AP separator");
        }
        if(*order) fail("extra AP placement");
        order=placements[0];
        for(int j=0;j<6;j++){
            int found=0;
            for(int i=0;i<8;i++){
                int z=placements[j][i]-'0';
                if((unsigned)z>=8 || (found & (1<<z))) fail("invalid AP placement");
                found|=1<<z;
            }
            if(2*(placements[j][0]-'0')!=(placements[j][1]-'0')+(placements[j][2]-'0'))
                fail("the first plane must be halfway between the next two");
        }
    }
    int first_orbit=atoi(argv[4]), last_orbit=atoi(argv[5]), occupied=0;
    if (first_orbit<0 || first_orbit>=last_orbit || last_orbit>Orbits) fail("orbit range");
    for (;order[count];count++) {
        int z=order[count]-'0';
        if ((unsigned)z>=8 || occupied&(1<<z) || count>=8) fail("heights");
        height[count]=z; occupied|=1<<z;
    }
    if (count<4) fail("at least four heights required");
    load(argv[1],catalog,Boards); load(argv[2],representatives,Orbits);
    build_index(); build_projections();
    for (int i=first_orbit;i<last_orbit;i++) {
        selected[0]=representatives[i]; build_initial(selected[0]);
        for (int j=0;j<Boards;j++) {
            selected[1]=catalog[j];
            Mask third=initial_mask(0,selected[1]),fourth=initial_mask(1,selected[1]);
            if (!enough(~third) || (!ap_mode && !enough(~fourth))) continue;
            completions[2]++;
            extend(2,third,fourth);
        }
    }
    printf("excluded %s over orbits [%d,%d); counts",argv[3],first_orbit,last_orbit);
    if(ap_mode) {
        for(int i=3;i<=needed;i++) printf(" %llu %llu",visited[i],survivors[i]);
    } else {
        for (int i=2;i<=count;i++) printf(" %llu",completions[i]);
    }
    printf("\n");
    return 0;
}
