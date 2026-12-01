extern unsigned int __compcert_va_int32(void *);
extern unsigned long long __compcert_va_int64(void *);
extern double __compcert_va_float64(void *);
extern void *__compcert_va_composite(void *, unsigned long long);
extern long long __compcert_i64_dtos(double);
extern unsigned long long __compcert_i64_dtou(double);
extern double __compcert_i64_stod(long long);
extern double __compcert_i64_utod(unsigned long long);
extern float __compcert_i64_stof(long long);
extern float __compcert_i64_utof(unsigned long long);
extern long long __compcert_i64_sdiv(long long, long long);
extern unsigned long long __compcert_i64_udiv(unsigned long long, unsigned long long);
extern long long __compcert_i64_smod(long long, long long);
extern unsigned long long __compcert_i64_umod(unsigned long long, unsigned long long);
extern long long __compcert_i64_shl(long long, int);
extern unsigned long long __compcert_i64_shr(unsigned long long, int);
extern long long __compcert_i64_sar(long long, int);
extern long long __compcert_i64_smulh(long long, long long);
extern unsigned long long __compcert_i64_umulh(unsigned long long, unsigned long long);
extern void __builtin_debug(int, ...);
extern int printf(signed char *, ...);
extern int putchar(int);
void init_grid(signed char *);
int neighbors(signed char *, int, int);
void world_step(signed char *, signed char *);
void set_cell(signed char *, int, int, signed char);
void print_grid(signed char *);
int main(void);
signed char const __stringlit_1[2] = "\012";

void init_grid(signed char *grid)
{
  int y;
  int x;
  y = 0;
  while (1) {
    if (! (y < 10)) {
      break;
    }
    x = 0;
    while (1) {
      if (! (x < 20)) {
        break;
      }
      *(grid + (y * 20 + x)) = 46;
      x = x + 1;
    }
    y = y + 1;
  }
}

int neighbors(signed char *grid, int x, int y)
{
  int count;
  int yo;
  int xo;
  register int $79;
  register int $78;
  register int $77;
  register int $76;
  count = 0;
  yo = y - 1;
  while (1) {
    if (! (yo <= y + 1)) {
      break;
    }
    if (yo >= 0) {
      $79 = (_Bool) (yo < 10);
    } else {
      $79 = 0;
    }
    if ($79) {
      xo = x - 1;
      while (1) {
        if (! (xo <= x + 1)) {
          break;
        }
        if (xo >= 0) {
          $76 = (_Bool) (xo < 20);
        } else {
          $76 = 0;
        }
        if ($76) {
          if (xo == x) {
            $78 = (_Bool) (yo == y);
          } else {
            $78 = 0;
          }
          $77 = (_Bool) !$78;
        } else {
          $77 = 0;
        }
        if ($77) {
          if (*(grid + (yo * 20 + xo)) == 42) {
            count = count + 1;
          }
        }
        xo = xo + 1;
      }
    }
    yo = yo + 1;
  }
  return count;
}

void world_step(signed char *old, signed char *new)
{
  int y;
  int x;
  int n;
  register int $77;
  register int $76;
  y = 0;
  while (1) {
    if (! (y < 10)) {
      break;
    }
    x = 0;
    while (1) {
      if (! (x < 20)) {
        break;
      }
      $76 = neighbors(old, x, y);
      n = $76;
      if (*(old + (y * 20 + x)) == 42) {
        if (n == 2) {
          $77 = 1;
        } else {
          $77 = (_Bool) (n == 3);
        }
        if ($77) {
          *(new + (y * 20 + x)) = 42;
        } else {
          *(new + (y * 20 + x)) = 46;
        }
      } else {
        if (n == 3) {
          *(new + (y * 20 + x)) = 42;
        } else {
          *(new + (y * 20 + x)) = 46;
        }
      }
      x = x + 1;
    }
    y = y + 1;
  }
}

void set_cell(signed char *grid, int x, int y, signed char cell_state)
{
  *(grid + (y * 20 + x)) = cell_state;
}

void print_grid(signed char *grid)
{
  int y;
  int x;
  y = 0;
  for (; 1; y = y + 1) {
    if (! (y < 10)) {
      break;
    }
    x = 0;
    for (; 1; x = x + 1) {
      if (! (x < 20)) {
        break;
      }
      putchar(*(grid + (y * 20 + x)));
    }
    printf(__stringlit_1);
  }
  printf(__stringlit_1);
}

int main(void)
{
  signed char grid1[200];
  signed char grid2[200];
  init_grid(grid1);
  set_cell(grid1, 9, 4, 42);
  set_cell(grid1, 9, 5, 42);
  set_cell(grid1, 9, 6, 42);
  set_cell(grid1, 8, 3, 42);
  set_cell(grid1, 8, 4, 42);
  set_cell(grid1, 8, 5, 42);
  print_grid(grid1);
  world_step(grid1, grid2);
  print_grid(grid2);
  world_step(grid2, grid1);
  print_grid(grid1);
  return 0;
}


