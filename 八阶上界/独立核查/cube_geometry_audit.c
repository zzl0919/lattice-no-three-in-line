/* Check every entry of the distributed C projection table against the three
   integer cross-product equations. Also emit the analogous full-cube table for
   comparison with the independent gcd-based Python implementation. */
#define main parallel_planes_entry
#include "parallel_planes.c"
#undef main
#if !__has_include(<stdio.h>)
extern unsigned long long fwrite(const void *, unsigned long long, unsigned long long, FILE *);
#endif
static int geom(int a,int b,int c) {
    int dx=(b&7)-(a&7), dy=((b>>3)&7)-((a>>3)&7), dz=(b>>6)-(a>>6);
    int ex=(c&7)-(a&7), ey=((c>>3)&7)-((a>>3)&7), ez=(c>>6)-(a>>6);
    return dx*ey==dy*ex && dx*ez==dz*ex && dy*ez==dz*ey;
}
int main(int argc,char **argv) {
    if(argc!=2) return 10;
    FILE *out=fopen(argv[1],"wb");
    if(!out) return 11;
    build_projections();
    unsigned entries=0,pairs=0;
    for(int a=0;a<512;a++) for(int b=0;b<a;b++) {
        Mask by_plane[8]={0};
        for(int c=0;c<512;c++) if(c!=a && c!=b && geom(a,b,c))
            by_plane[c>>6]|=1ULL<<(c&63);
        if(fwrite(by_plane,sizeof(Mask),8,out)!=8) return 12;
        pairs++;
        int u=a>>6, v=b>>6;
        if(u==v) continue;
        for(int w=0;w<8;w++) {
            if(u==w || v==w) continue;
            if(projected[u][v][w][a&63][b&63]!=by_plane[w] ||
               projected[v][u][w][b&63][a&63]!=by_plane[w]) return 13;
            entries+=2;
        }
    }
    if(fclose(out)) return 14;
    for(int p=0;p<64;p++) if(transpose(1ULL<<p)!=(1ULL<<((p%8)*8+p/8))) return 15;
    printf("C integer cross products: every %u distinct-height directed projection verified.\n",entries);
    printf("Produced all %u full-cube pair masks and verified all 64 transpose basis vectors.\n",pairs);
    return 0;
}
