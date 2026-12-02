/* Independent direct audit of the unrestricted 8 by 8 by 4 slab at 61. */
typedef unsigned long long U;
extern int printf(const char *, ...);
extern int atoi(const char *);
#define B(x) (1ULL << (x))
#define LO(x) __builtin_ctzll(x)
#define PC(x) __builtin_popcountll(x)
static U board[2][80000], reps[10015], pairline[64][64], proj[8][8][8][64][64],
    lut[2][8][256];
static int nb[2], nr, group[28][37][37], chain[28][80000], pairs[8][8],
    pat[256], avail[256][36], na[256], z[4], q[4];
static U scanned, third, solutions, panels, exteriorGaps[65], panel[4];
static int exterior, sourceHeight = 4;
static void checkLast(U d);
static void process(U A, U Bv, U C, U deadAB);
static U preA, preB, preD;
static U firstHit[64], secondHit[80000][64], *currentSecond;
static U extend(U picked, int pos) {
  U ban = 0;
  while (picked) {
    int a = LO(picked);
    picked &= picked - 1;
    ban |= pairline[a][pos];
  }
  return ban;
}

/* Adaptive row search; remaining capacity counted separately in every row. */
static int fill(U allowed, U picked, unsigned rows, int left, int generate) {
  if (left == 0) {
    if (generate >= 0)
      board[generate][nb[generate]++] = picked;
    else if (generate == -2)
      checkLast(picked);
    else if (generate == -3)
      process(preA, preB, picked, preD);
    return 1;
  }
  int row = -1, degree = 100, cap = 0;
  unsigned rr = rows;
  while (rr) {
    int r = __builtin_ctz(rr);
    rr &= rr - 1;
    int d = PC(255ULL & (allowed >> (8 * r)));
    if (d < degree) {
      degree = d;
      row = r;
    }
    cap += d > 2 ? 2 : d;
  }
  if (cap < left || row < 0)
    return 0;
  U bits = allowed & (255ULL << (8 * row));
  U nxt = allowed & ~(255ULL << (8 * row));
  rows &= ~(1U << row);
  int min = left - (cap - (degree > 2 ? 2 : degree)), acc = 0;
  if (min <= 0) {
    acc += fill(nxt, picked, rows, left, generate);
    if (acc && generate == -1)
      return 1;
  }
  while (bits) {
    int a = LO(bits);
    bits &= bits - 1;
    U kill = extend(picked, a);
    if (min <= 1) {
      acc += fill(nxt & ~kill, picked | B(a), rows, left - 1, generate);
      if (acc && generate == -1)
        return 1;
    }
    if (left < 2)
      continue;
    U extra = bits & ~kill;
    while (extra) {
      int b = LO(extra);
      extra &= extra - 1;
      U blocked = kill | extend(picked | B(a), b);
      acc +=
          fill(nxt & ~blocked, picked | B(a) | B(b), rows, left - 2, generate);
      if (acc && generate == -1)
        return 1;
    }
  }
  return acc;
}
static U canon(U p) {
  U best = p;
  for (int sw = 0; sw < 2; sw++)
    for (int hx = 0; hx < 2; hx++)
      for (int hy = 0; hy < 2; hy++) {
        U m = p, t = 0;
        while (m) {
          int i = LO(m);
          m &= m - 1;
          int a = sw ? i / 8 : i % 8, b = sw ? i % 8 : i / 8;
          t |= B((hx ? 7 - a : a) + 8 * (hy ? 7 - b : b));
        }
        if (t < best)
          best = t;
      }
  return best;
}
static int col(int a, int za, int b, int zb, int c, int zc) {
  int x = b % 8 - a % 8, y = b / 8 - a / 8, zv = zb - za, u = c % 8 - a % 8,
      v = c / 8 - a / 8, w = zc - za;
  return x * v == u * y && x * w == u * zv && y * w == v * zv;
}
static void init(void) {
  for (int a = 0; a < 64; a++)
    for (int b = 0; b < 64; b++)
      if (a != b)
        for (int c = 0; c < 64; c++)
          if (c != a && c != b && col(a, 0, b, 0, c, 0))
            pairline[a][b] |= B(c);
  fill(~0ULL, 0, 255, 15, 0);
  fill(~0ULL, 0, 255, 16, 1);
  int rtype = q[0] - 15;
  for (int i = 0; i < nb[rtype]; i++)
    if (canon(board[rtype][i]) == board[rtype][i])
      reps[nr++] = board[rtype][i];
  int next = 0;
  for (int p = 1; p < 256; p++)
    if (PC(p) <= 2)
      pat[p] = ++next;
  for (int mask = 0; mask < 256; mask++)
    for (int p = 1; p < 256; p++)
      if (pat[p] && (mask & p) == p)
        avail[mask][na[mask]++] = pat[p];
  int j = 0;
  for (int a = 0; a < 8; a++)
    for (int b = a + 1; b < 8; b++, j++) {
      pairs[a][b] = j;
      for (int k = 0; k < nb[0]; k++) {
        U m = board[0][k];
        int v = pat[255 & (m >> (8 * a))], w = pat[255 & (m >> (8 * b))];
        chain[j][k] = group[j][v][w];
        group[j][v][w] = k + 1;
      }
    }
  for (int za = 0; za < sourceHeight; za++)
    for (int zb = 0; zb < sourceHeight; zb++)
      for (int zc = 0; zc < (exterior ? 8 : sourceHeight); zc++)
        if (za != zb && za != zc && zb != zc)
          for (int a = 0; a < 64; a++)
            for (int b = 0; b < 64; b++)
              for (int c = 0; c < 64; c++)
                if (col(a, za, b, zb, c, zc))
                  proj[za][zb][zc][a][b] |= B(c);
}
static U attack(U a, int za, U b, int zb, int to) {
  U d = 0;
  while (a) {
    int i = LO(a);
    a &= a - 1;
    U t = b;
    while (t) {
      int j = LO(t);
      t &= t - 1;
      d |= proj[za][zb][to][i][j];
    }
  }
  return d;
}
static int capacity(U free, int minimum) {
  unsigned any = 0, more = 0, total = 0;
  for (int r = 0; r < 8; r++) {
    unsigned v = (unsigned)(free >> (8 * r)) & 255;
    total += (v != 0) + ((v & (v - 1)) != 0);
  }
  if ((int)total < minimum)
    return 0;
  /* A bit at a column position in two distinct rows can count twice at most. */
  any = more = 0;
  for (int r = 0; r < 8; r++) {
    unsigned v = (unsigned)(free >> (8 * r)) & 255;
    more |= any & v;
    any |= v;
  }
  return PC(any) + PC(more) >= minimum;
}
static void checkLast(U d) {
  ++panels;
  panel[z[3]] = d;
  if (exterior >= 3 && panels <= 4) {
    printf("panel %llu %llu %llu %llu\n", panel[0], panel[1], panel[2],
           panel[3]);
  }
  for (int mirror = 0; mirror < 2; mirror++) {
    int sum = 0;
    for (int target = 4; target < 8; target++) {
      U all = ~0ULL;
      for (int i = 0; i < 4; i++)
        for (int j = i + 1; j < 4; j++)
          all &= ~attack(panel[mirror ? 3 - i : i], i,
                         panel[mirror ? 3 - j : j], j, target);
      int cap = 16;
      while (cap && !capacity(all, cap))
        --cap;
      while (cap && !fill(all, 0, 255, cap, -1))
        --cap;
      sum += cap;
    }
    exteriorGaps[sum]++;
  }
}
static void process(U A, U Bv, U C, U deadAB) {
  ++third;
  U banned = deadAB, t = C;
  while (t) {
    int i = LO(t);
    t &= t - 1;
    banned |= firstHit[i] | currentSecond[i];
  }
  if (exterior) {
    panel[z[0]] = A;
    panel[z[1]] = Bv;
    panel[z[2]] = C;
    if (fill(~banned, 0, 255, q[3], -2))
      ++solutions;
  } else if (fill(~banned, 0, 255, q[3], -1)) {
    ++solutions;
  }
}
static void run(U A) {
  for (int i = 0; i < 64; i++)
    firstHit[i] = attack(A, z[0], B(i), z[2], z[3]);
  for (int h = 0; h < 2; h++)
    for (int r = 0; r < 8; r++)
      for (int v = 1; v < 256; v++)
        lut[h][r][v] =
            lut[h][r][v & (v - 1)] |
            attack(A, z[0], B(8 * r + __builtin_ctz(v)), z[1], z[2 + h]);
  for (int b = 0; b < nb[q[1] - 15]; b++) {
    currentSecond = secondHit[b];
    U Bv = board[q[1] - 15][b], leave = ~0ULL, D = 0;
    for (int r = 0; r < 8; r++) {
      int v = 255 & (Bv >> (8 * r));
      leave &= ~lut[0][r][v];
      D |= lut[1][r][v];
    }
    ++scanned;
    if (q[0] == 15 && (!capacity(~D, q[3]) || !capacity(leave, q[2])))
      continue;
    if (q[0] == 15 && q[3] == 14 && exterior > 1 && !fill(~D, 0, 255, q[3], -1))
      continue;
    if (q[2] == 14) {
      preA = A;
      preB = Bv;
      preD = D;
      fill(leave, 0, 255, q[2], -3);
      continue;
    }
    if (q[2] == 16) {
      for (int c = 0; c < nb[1]; c++) {
        U C = board[1][c];
        if ((C & leave) == C)
          process(A, Bv, C, D);
      }
      continue;
    }
    int a = -1, am = 0, bm = 0, rb = -1, ca = 100, cb = 100, cap = 0;
    for (int r = 0; r < 8; r++) {
      int m = 255 & (leave >> (8 * r)), k = PC(m);
      cap += k < 2 ? k : 2;
      if (k < ca) {
        rb = a;
        bm = am;
        cb = ca;
        a = r;
        am = m;
        ca = k;
      } else if (k < cb) {
        rb = r;
        bm = m;
        cb = k;
      }
    }
    if (cap < 15)
      continue;
    if (a > rb) {
      int i = a;
      a = rb;
      rb = i;
      i = am;
      am = bm;
      bm = i;
    }
    int j = pairs[a][rb];
    for (int x = 0; x < na[am]; x++)
      for (int y = 0; y < na[bm]; y++) {
        for (int w = group[j][avail[am][x]][avail[bm][y]]; w;
             w = chain[j][w - 1]) {
          U C = board[0][w - 1];
          if ((C & leave) == C)
            process(A, Bv, C, D);
        }
      }
  }
}
int main(int argc, char **argv) {
  for (int i = 0; i < 4; i++) {
    z[i] = argv[1][i] - '0';
    q[i] = atoi(argv[2 + i]);
  }
  exterior = argc >= 9 ? atoi(argv[8]) : 0;
  init();
  if (nb[0] != 79968 || nb[1] != 380 || nr != (q[0] == 15 ? 10015 : 57))
    return 1;
  for (int b = 0; b < nb[q[1] - 15]; b++)
    for (int i = 0; i < 64; i++)
      secondHit[b][i] = attack(board[q[1] - 15][b], z[1], B(i), z[2], z[3]);
  int lo = argc >= 8 ? atoi(argv[6]) : 0, hi = argc >= 8 ? atoi(argv[7]) : nr;
  for (int i = lo; i < hi; i++)
    run(reps[i]);
  printf("%s %d %d %d %d size15=%d size16=%d representatives=%d pairs=%llu "
         "admissibleTriples=%llu extendible=%llu\n",
         argv[1], q[0], q[1], q[2], q[3], nb[0], nb[1], nr, scanned, third,
         solutions);
  if (exterior) {
    printf("panels=%llu, exterior capacities for both orientations:", panels);
    for (int i = 0; i <= 64; i++)
      if (exteriorGaps[i])
        printf(" %d:%llu", i, exteriorGaps[i]);
    printf("\n");
  }
  return 0;
}
