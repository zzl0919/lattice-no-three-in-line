/* Integer checker for 60-point 8 x 8 x 4 slabs and their extensions
   inside an 8 x 8 x 8 cube. Recomputes every planar catalog.
   cc -O3 -std=c11 verify_cube118.c -o verify_cube118
   Run with no arguments, or run all disjoint shards k N, k=0,...,N-1. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
/* Some standalone Clang distributions ship their C runtime without headers. */
extern int printf(const char *, ...);
extern int fflush(void *);
extern int abs(int);
extern int atoi(const char *);
extern void exit(int);
#endif
typedef unsigned long long U;
#define NS 79968
static U board[NS], chosen[8], tab[8][8][8][64][64], rowattack[8][256], cnt[9];
static int head[56][36 * 36 * 36], nxt[56][NS], tri[8][8][8];
static int code[256], nopt[256], opt[256][36], sing[36], pc[256];
static int found;
static U reps15[10015], firstToFourth[64], secondToFourth[NS][64];
static U deadFromTwo, combined[64];
static int combinedReady, secondBoardNumber, part, parts = 1, greatestExterior;

static void setup_rows(void) {
  int n = 0;
  for (int i = 1; i < 256; i++) {
    pc[i] = __builtin_popcount(i);
    if (pc[i] <= 2) {
      code[i] = n;
      sing[n++] = (pc[i] == 1);
    }
  }
  for (int v = 0; v < 256; v++)
    for (int m = 1; m < 256; m++)
      if (pc[m] <= 2 && (v & m) == m)
        opt[v][nopt[v]++] = code[m];
}
/* Index all 15-point boards by each possible triple of planar rows. */
static void setup_catalog_index_and_projections(void) {
  int idx = 0;
  for (int a = 0; a < 8; a++)
    for (int b = a + 1; b < 8; b++)
      for (int c = b + 1; c < 8; c++) {
        tri[a][b][c] = idx;
        for (int i = 0; i < NS; i++) {
          U m = board[i];
          int k =
              (code[(m >> (8 * a)) & 255] * 36 + code[(m >> (8 * b)) & 255]) *
                  36 +
              code[(m >> (8 * c)) & 255];
          nxt[idx][i] = head[idx][k];
          head[idx][k] = i + 1;
        }
        idx++;
      }
  for (int za = 0; za < 8; za++)
    for (int zb = 0; zb < 8; zb++)
      for (int zc = 0; zc < 8; zc++) {
        if (za == zb || za == zc || zb == zc)
          continue;
        for (int a = 0; a < 64; a++)
          for (int b = 0; b < 64; b++) {
            int j = zb - za, k = zc - za;
            int x = (a % 8) * j + (b % 8 - a % 8) * k,
                y = (a / 8) * j + (b / 8 - a / 8) * k;
            if (x % j || y % j || x / j < 0 || x / j >= 8 || y / j < 0 ||
                y / j >= 8)
              continue;
            tab[za][zb][zc][a][b] = (U)1 << (x / j + 8 * (y / j));
          }
      }
}
static U exclusion(int u, int v, int to, U a, U b) {
  U dead = 0;
  while (a) {
    int i = __builtin_ctzll(a);
    a &= a - 1;
    U *row = tab[u][v][to][i], x = b;
    while (x) {
      int j = __builtin_ctzll(x);
      x &= x - 1;
      dead |= row[j];
    }
  }
  return dead;
}

static int critical[4], lev[4];
static U maxboards[380], reps16[57], coll[64][64];
static int count15, count16, countReps;
static void accept(int depth, U candidate);
static void choose(int depth, int row, int left, U selected, U blocked);
static int enough_rows(int row, int left, U dead) {
  int hi = 0;
  for (int j = row; j < 8; j++) {
    int n = pc[(~dead >> (8 * j)) & 255];
    hi += n < 2 ? n : 2;
  }
  return hi >= left;
}
static U newdead(U chosen, int p) {
  U bad = 0;
  while (chosen) {
    int j = __builtin_ctzll(chosen);
    chosen &= chosen - 1;
    bad |= coll[p][j];
  }
  return bad;
}
static void choose(int depth, int row, int left, U selected, U blocked) {
  if (found)
    return;
  if (!left) {
    accept(depth, selected);
    return;
  }
  if (row == 8 || !enough_rows(row, left, blocked))
    return;
  int min = left - 2 * (7 - row), free = (((~blocked) >> (8 * row)) & 255);
  if (min <= 0)
    choose(depth, row + 1, left, selected, blocked);
  while (free && !found) {
    int ix = __builtin_ctz(free);
    free &= free - 1;
    int a = 8 * row + ix;
    U ba = (U)1 << a;
    U dead = blocked | newdead(selected, a);
    if (min <= 1)
      choose(depth, row + 1, left - 1, selected | ba, dead);
    if (left < 2)
      continue;
    int next = free & (int)(~dead >> (8 * row));
    while (next && !found) {
      int iy = __builtin_ctz(next);
      next &= next - 1;
      int b = 8 * row + iy;
      choose(depth, row + 1, left - 2, selected | ba | ((U)1 << b),
             dead | newdead(selected | ba, b));
    }
  }
}
static void enumerate(int depth, U dead) {
  if (found)
    return;
  if (critical[depth] == 16) {
    for (int i = 0; i < 380 && !found; i++)
      if (!(maxboards[i] & dead))
        accept(depth, maxboards[i]);
    return;
  }
  if (critical[depth] != 15) {
    choose(depth, 0, critical[depth], 0, dead);
    return;
  }

  int row[3] = {0, 1, 2}, bytes[8], qual[3] = {100, 100, 100}, ones = 0;
  U permitted = ~dead;
  int col = 0, twocol = 0;
  for (int i = 0; i < 8; i++) {
    int v = (permitted >> (8 * i)) & 255, r = pc[v];
    if (!r || (r == 1 && ++ones > 1))
      return;
    twocol |= col & v;
    col |= v;
    bytes[i] = v;
    if (r < qual[2]) {
      int h = 2;
      while (h && r < qual[h - 1]) {
        row[h] = row[h - 1];
        qual[h] = qual[h - 1];
        h--;
      }
      row[h] = i;
      qual[h] = r;
    }
  }
  if (col != 255 || pc[twocol] < 7)
    return;
  if (row[0] > row[1]) {
    int t = row[0];
    row[0] = row[1];
    row[1] = t;
  }
  if (row[1] > row[2]) {
    int t = row[1];
    row[1] = row[2];
    row[2] = t;
  }
  if (row[0] > row[1]) {
    int t = row[0];
    row[0] = row[1];
    row[1] = t;
  }
  int tag = tri[row[0]][row[1]][row[2]], u = bytes[row[0]], v = bytes[row[1]],
      w = bytes[row[2]];
  for (int a = 0; a < nopt[u]; a++) {
    int h = opt[u][a];
    for (int b = 0; b < nopt[v]; b++) {
      int j = opt[v][b], s = sing[h] + sing[j];
      if (s > 1)
        continue;
      int pre = (h * 36 + j) * 36;
      for (int c = 0; c < nopt[w]; c++) {
        int k = opt[w][c];
        if (s + sing[k] > 1)
          continue;
        for (int x = head[tag][pre + k]; x; x = nxt[tag][x - 1]) {
          U candidate = board[x - 1];
          if (candidate & dead)
            continue;

          accept(depth, candidate);
          if (found)
            return;
        }
      }
    }
  }
}
/* Row and column counts give an upper bound even after discarding
   all collinearities among the exterior cells. Both height orientations
   are needed because the slab has an exterior on one side. */
static int exterior_cap(int reversed) {
  int cap = 0;
  for (int z = 4; z < 8; z++) {
    U forbidden = 0;
    for (int a = 0; a < 4; a++)
      for (int b = a + 1; b < 4; b++)
        forbidden |=
            exclusion(reversed ? 3 - lev[a] : lev[a],
                      reversed ? 3 - lev[b] : lev[b], z, chosen[a], chosen[b]);
    U free = ~forbidden;
    int rows = 0, cols = 0;
    for (int i = 0; i < 8; i++) {
      int nr = pc[(free >> (8 * i)) & 255];
      int nc = __builtin_popcountll((free >> i) & 0x0101010101010101ULL);
      rows += nr < 2 ? nr : 2;
      cols += nc < 2 ? nc : 2;
    }
    cap += rows < cols ? rows : cols;
  }
  return cap;
}
static void accept(int depth, U candidate) {
  if (depth == -15) {
    if (count15 >= NS)
      exit(2);
    board[count15++] = candidate;
    return;
  }
  if (depth == -16) {
    if (count16 >= 380)
      exit(2);
    maxboards[count16++] = candidate;
    return;
  }

  cnt[depth + 1]++;
  chosen[depth] = candidate;
  if (depth == 3) {
#if defined(EXPORT_SLAB_MASKS)
    U planes[4];
    for (int i = 0; i < 4; i++)
      planes[lev[i]] = chosen[i];
    printf("SLAB %llu %llu %llu %llu\n", planes[0], planes[1], planes[2], planes[3]);
#endif
    int ab = exterior_cap(0), ba = exterior_cap(1);
    int upper = ab > ba ? ab : ba;
    if (upper > greatestExterior)
      greatestExterior = upper;
    if (upper > 30) {
      printf("Exterior bound exceeds 30.\n");
      exit(1);
    }
    return;
  }
  /* A third accepted planar board fixes all three pairs of layers
     that block points at the fourth height. A pair already fixed for
     this branch is evaluated once. */
  if (!combinedReady) {
    deadFromTwo = exclusion(lev[0], lev[1], lev[3], chosen[0], chosen[1]);
    for (int i = 0; i < 64; i++)
      combined[i] = firstToFourth[i] | secondToFourth[secondBoardNumber][i];
    combinedReady = 1;
  }
  U forbidden = deadFromTwo;
  while (candidate) {
    int i = __builtin_ctzll(candidate);
    candidate &= candidate - 1;
    forbidden |= combined[i];
  }
  enumerate(3, forbidden);
}

/* Only the starting board is reduced by the eight grid symmetries. Every
   remaining board is taken in all labelled orientations. */
static U canonical(U board_mask) {
  U best = board_mask;
  for (int transpose = 0; transpose < 2; transpose++)
    for (int flipx = 0; flipx < 2; flipx++)
      for (int flipy = 0; flipy < 2; flipy++) {
        U moving = board_mask, mapped = 0;
        while (moving) {
          int p = __builtin_ctzll(moving);
          moving &= moving - 1;
          int x = transpose ? p / 8 : p % 8, y = transpose ? p % 8 : p / 8;
          if (flipx)
            x = 7 - x;
          if (flipy)
            y = 7 - y;
          mapped |= (U)1 << (x + 8 * y);
        }
        if (mapped < best)
          best = mapped;
      }
  return best;
}
static void setup_planar_catalogs(void) {
  for (int a = 0; a < 64; a++)
    for (int b = 0; b < 64; b++)
      if (a != b)
        for (int c = 0; c < 64; c++)
          if (c != a && c != b &&
              (a % 8 - b % 8) * (a / 8 - c / 8) ==
                  (a / 8 - b / 8) * (a % 8 - c % 8))
            coll[a][b] |= (U)1 << c;
  choose(-15, 0, 15, 0, 0);
  choose(-16, 0, 16, 0, 0);
  if (count15 != NS || count16 != 380)
    exit(2);
  for (int i = 0; i < 380; i++)
    if (canonical(maxboards[i]) == maxboards[i]) {
      if (countReps >= 57)
        exit(2);
      reps16[countReps++] = maxboards[i];
    }
  if (countReps != 57)
    exit(2);
  int total = 0;
  for (int i = 0; i < NS; i++)
    if (canonical(board[i]) == board[i]) {
      if (total >= 10015)
        exit(2);
      reps15[total++] = board[i];
    }
  if (total != 10015)
    exit(2);
}
/* Resolve a profile. Ordering the layers merely changes the order of an
   exhaustive nested search. Prefer a large board and then a near midpoint. */
static void compute_profile(const int size[4]) {
  int best = -1;
  for (int a = 0; a < 4; a++)
    for (int b = 0; b < 4; b++)
      if (a != b)
        for (int c = 0; c < 4; c++)
          if (c != a && c != b) {
            int d = 6 - a - b - c, j = b - a, k = c - a;
            int geometry =
                2 * k == j
                    ? 4
                    : (k == -j || k == 2 * j
                           ? 3
                           : (abs(k) < 2 * abs(j) && abs(j - k) < 2 * abs(j)
                                  ? 2
                                  : 1));
            int rank = ((size[a] * 17 + size[b]) * 17 + size[c]) * 5 + geometry;
            if (rank > best) {
              best = rank;
              lev[0] = a;
              lev[1] = b;
              lev[2] = c;
              lev[3] = d;
            }
          }
  if (size[0] == 15 && size[1] == 15 && size[2] == 15 && size[3] == 15) {
    lev[0] = 2;
    lev[1] = 1;
    lev[2] = 3;
    lev[3] = 0;
  }
  for (int i = 0; i < 4; i++)
    critical[i] = size[lev[i]];
  if (critical[0] < 15 || critical[1] < 15 || critical[2] < 14)
    exit(3);
  for (int i = 0; i < 9; i++)
    cnt[i] = 0;
  found = 0;
  greatestExterior = 0;
  U *roots = critical[0] == 16 ? reps16 : reps15;
  int rootCount = critical[0] == 16 ? 57 : 10015;
  U *v = critical[1] == 16 ? maxboards : board;
  int nn = critical[1] == 16 ? 380 : NS;
  for (int j = 0; j < nn; j++)
    for (int i = 0; i < 64; i++)
      secondToFourth[j][i] = exclusion(lev[1], lev[2], lev[3], v[j], (U)1 << i);
  for (int r = part; r < rootCount; r += parts) {
    U anchor = chosen[0] = roots[r];
    for (int i = 0; i < 64; i++)
      firstToFourth[i] = exclusion(lev[0], lev[2], lev[3], anchor, (U)1 << i);
    for (int y = 0; y < 8; y++) {
      U single[8];
      for (int x = 0; x < 8; x++)
        single[x] =
            exclusion(lev[0], lev[1], lev[2], anchor, (U)1 << (8 * y + x));
      for (int m = 1; m < 256; m++)
        rowattack[y][m] = rowattack[y][m & (m - 1)] | single[__builtin_ctz(m)];
    }
    for (int j = 0; j < nn && !found; j++) {
      U a = chosen[1] = v[j], dead = 0;
      for (int t = 0; t < 8; t++) {
        dead |= rowattack[t][a & 255];
        a >>= 8;
      }
      combinedReady = 0;
      secondBoardNumber = j;
      enumerate(2, dead);
    }
  }

  printf("profile %d %d %d %d triples %llu slabs %llu exterior %d\n", size[0],
         size[1], size[2], size[3], cnt[3], cnt[4], greatestExterior);
  fflush(0);
}
/* A direct 3D cross-product test, independent of the projection routine. */
static void check_witness(void) {
  const U m[4] = {729885231545091120ULL, 1732056823810233410ULL,
                  77762009084594456ULL, 3495932687281168650ULL};
  int v[60][3], n = 0;
  for (int z = 0; z < 4; z++)
    for (int p = 0; p < 64; p++)
      if ((m[z] >> p) & 1) {
        if (n >= 60)
          exit(4);
        v[n][0] = p % 8;
        v[n][1] = p / 8;
        v[n][2] = z;
        n++;
      }
  if (n != 60)
    exit(4);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++)
      for (int k = 0; k < j; k++) {
        int a[3], b[3];
        for (int u = 0; u < 3; u++) {
          a[u] = v[i][u] - v[k][u];
          b[u] = v[j][u] - v[k][u];
        }
        if (a[0] * b[1] == a[1] * b[0] && a[1] * b[2] == a[2] * b[1] &&
            a[0] * b[2] == a[2] * b[0])
          exit(4);
      }
  printf("Verified all 34220 triples of the 60-point witness.\n");
}
int main(int argc, char **argv) {
  if (argc == 3) {
    part = atoi(argv[1]);
    parts = atoi(argv[2]);
  } else if (argc != 1) {
    printf("Use either no arguments or zero_based_part total_parts.\n");
    return 2;
  }
  if (parts < 1 || part < 0 || part >= parts || parts > 10015)
    return 2;
  check_witness();
  setup_rows();
  setup_planar_catalogs();
  setup_catalog_index_and_projections();
  printf("Planar catalogs: %d with 15, %d with 16, %d full-board symmetry "
         "representatives.\n",
         count15, count16, countReps);
  int profiles = 0;
  for (int a = 0; a <= 16; a++)
    for (int b = 0; b <= 16; b++)
      for (int c = 0; c <= 16; c++) {
        int d = 60 - a - b - c;
        if (d < 0 || d > 16)
          continue;
        /* Use one of (a,b,c,d) and its reversal. */
        if (a > d || (a == d && b > c))
          continue;
        int size[4] = {a, b, c, d};
        compute_profile(size);
        profiles++;
      }
  if (profiles != 19)
    exit(3);
  printf("Verified all 19 profiles in part %d of %d.\n", part, parts);
  return 0;
}
