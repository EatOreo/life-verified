#include <stdio.h>
#include <string.h>

#define ROWS 10
#define COLS 20
#define DEAD '.'
#define ALIVE '*'

#define MAX(a, b) ((a) > (b) ? (a) : (b))
#define MIN(a, b) ((a) < (b) ? (a) : (b))

#define CELL(grid, x, y) grid[y*COLS + x]

/*@
  PROOF verif_life.v:body_set_cell
  SPEC life_spec.v:set_cell_spec <{
    DECLARE _set_cell
    WITH sh: share, rows: Z, cols: Z, p: val, g: grid, x: Z, y: Z, alive: bool
    PRE [ tptr tschar, tint, tint, tschar ]
      PROP  (
        writable_share sh;
        rows = 10; cols = 20;
        0 <= x < cols; 0 <= y < rows
      )
      PARAMS (
        p; Vint (Int.repr x);
        Vint (Int.repr y);
        Vint (Int.repr (alive_to_Z alive))
      )
      SEP (gridrep sh rows cols g p)
    POST [ tvoid ]
      PROP ()
      RETURN ()
      SEP (gridrep sh rows cols (upd_grid g y x alive) p)
  }>
*/
void set_cell(char *grid, int x, int y, char cell_state) {
  CELL(grid, x, y) = cell_state;
}

/*@
  PROOF verif_life.v:body_init
  SPEC life_spec.v:init_spec <{
    WITH p: val, sh: share, rows: Z, cols: Z
    PRE [ tptr tschar ]
      PROP  (writable_share sh; rows = 10; cols = 20)
      PARAMS (p)
      SEP (data_at_ sh (tarray tschar (rows * cols)) p)
    POST [ tvoid ]
      PROP ()
      RETURN ()
      SEP (gridrep sh rows cols dead_grid p)
  }>
*/
void init_grid(char *grid) {
  int y = 0;
  /*@
    INV life_spec.v:init_grid_outer_loop_inv <{
      EX y : Z,
      PROP (
        writable_share sh;
        rows = 10; cols = 20; 0 <= y <= rows
      )
      LOCAL (temp _grid p; temp _y (Vint (Int.repr y)))
      SEP (gridseg sh rows cols dead_grid p (Z.to_nat (y*cols)))
    }>
  */
  while (y < ROWS) {
    int x = 0;
    /*@
      INV life_spec.v:init_grid_inner_loop_inv <{
        EX x : Z,
        PROP (
          writable_share sh;
          rows = 10; cols = 20; 
          0 <= y < rows; 0 <= x <= cols
        )
        LOCAL (
          temp _grid p;
          temp _y (Vint (Int.repr y));
          temp _x (Vint (Int.repr x))
        )
        SEP (gridseg sh rows cols dead_grid p (Z.to_nat (y*cols + x)))
      }>
    */
    while (x < COLS) {
      CELL(grid, x, y) = DEAD;
      x++;
    }
    y++;
  }
  // memset(grid, DEAD, ROWS*COLS);
}

/*@
  PROOF verif_life.v:body_neighbors
  SPEC life_spec.v:neighbors_spec <{
    DECLARE _neighbors
    WITH sh: share, rows: Z, cols: Z, p: val, g: grid, x: Z, y: Z
    PRE [ tptr tschar, tint, tint ]
      PROP  (
        readable_share sh;
        rows = 10; cols = 20;
        0 <= x < cols; 0 <= y < rows
      )
      PARAMS (p; Vint (Int.repr x); Vint (Int.repr y))
      SEP (gridrep sh rows cols g p)
    POST [ tint ]
      PROP ()
      RETURN (Vint (Int.repr (alive_neighbors rows cols g x y)))
      SEP (gridrep sh rows cols g p)
  }>
*/
int neighbors(char *grid, int x, int y) {
  int count = 0;
  int yo = y-1;
  /*@
    INV life_spec.v:neighbors_outer_inv <{
      EX yo : Z, EX count : Z,
      PROP (
        0 <= x < cols; 0 <= y < rows;
        y-1 <= yo <= y+2;
        count = alive_neighbors_n_of_9 rows cols g x y (3 * Z.to_nat (yo - (y - 1)))
      )
      LOCAL (
        temp _grid p;
        temp _x (Vint (Int.repr x));
        temp _y (Vint (Int.repr y));
        temp _yo (Vint (Int.repr yo));
        temp _count (Vint (Int.repr count))
      )
      SEP (gridrep sh rows cols g p)
    }>
  */
  while (yo <= y+1) {
    if (yo >= 0 && yo < ROWS) {
      int xo = x-1; 
      /*@
        INV life_spec.v:neighbors_inner_inv <{
          EX xo : Z, EX count' : Z,
          PROP (
            0 <= x < cols; 0 <= y < rows;
            y-1 <= yo <= y+2;
            x-1 <= xo <= x+2;
            count' = alive_neighbors_n_of_9 rows cols g x y (3 * Z.to_nat (yo - (y - 1)) + Z.to_nat (xo - (x - 1)))
          )
          LOCAL (
            temp _grid p;
            temp _x (Vint (Int.repr x));
            temp _y (Vint (Int.repr y));
            temp _xo (Vint (Int.repr xo));
            temp _yo (Vint (Int.repr yo));
            temp _count (Vint (Int.repr count'))
          )
          SEP (gridrep sh rows cols g p)
        }>
      */
      while (xo <= x+1) {
        if (xo >= 0 && xo < COLS && !(xo == x && yo == y)) {
          if (CELL(grid, xo, yo) == ALIVE) count++;
        }
        xo++;
      }
    }
    yo++;
  }
  return count;
}

/*@
  PROOF verif_life.v:body_world_step
  SPEC life_spec.v:world_step_spec <{
    DECLARE _world_step
    WITH sh_old: share, sh_new: share, rows: Z, cols: Z, p_old: val, p_new: val, g_old: grid, g_new: grid
    PRE [ tptr tschar, tptr tschar ]
      PROP  (
        readable_share sh_old;
        writable_share sh_new;
        rows = 10; cols = 20
      )
      PARAMS (p_old; p_new)
      SEP (
        gridrep sh_old rows cols g_old p_old;
        data_at_ sh_new (tarray tschar (rows * cols)) p_new
      )
    POST [ tvoid ]
      PROP (
        forall (x y : Z), 0 <= x < cols -> 0 <= y < rows ->
          (g_old x y = true /\ alive_neighbors rows cols g_old x y < 2 -> g_new x y = false)
          /\ (g_old x y = true /\ (alive_neighbors rows cols g_old x y = 2 \/ alive_neighbors rows cols g_old x y = 3) -> g_new x y = true)
          /\ (g_old x y = true /\ alive_neighbors rows cols g_old x y > 3 -> g_new x y = false)
          /\ (g_old x y = false /\ alive_neighbors rows cols g_old x y = 3 -> g_new x y = true)
      )
      RETURN ()
      SEP (
        gridrep sh_old rows cols g_old p_old;
        gridrep sh_new rows cols g_new p_new
      )
  }>
*/
void world_step(char *old, char *new) {
  for (int y = 0; y < ROWS; y++) {
    for (int x = 0; x < COLS; x++) {
      int n = neighbors(old, x, y);
      if (CELL(old, x, y) == ALIVE) {
        if (n == 2 || n == 3) {
          set_cell(new, x, y, ALIVE);
        }
        else {
          set_cell(new, x, y, DEAD);
        }
      } else if (n == 3) {
          set_cell(new, x, y, ALIVE);
      }
      else {
        set_cell(new, x, y, DEAD);
      }
    }
  }
}

void print_grid(char *grid) {
  for (int y = 0; y < ROWS; y++) {
    for (int x = 0; x < COLS; x++) {
      putchar(CELL(grid, x, y));
      // printf("%d", neighbors(grid, x, y));
    }
    printf("\n");
  }
  printf("\n");
}

// ccomp life.c && ./a.out
int main() {
  char grid1[COLS*ROWS];
  init_grid(grid1);
  char grid2[COLS*ROWS];
  set_cell(grid1, 9, 4, ALIVE);
  set_cell(grid1, 9, 5, ALIVE);
  set_cell(grid1, 9, 6, ALIVE);
  set_cell(grid1, 8, 3, ALIVE);
  set_cell(grid1, 8, 4, ALIVE);
  set_cell(grid1, 8, 5, ALIVE);
  print_grid(grid1);
  world_step(grid1, grid2);
  print_grid(grid2);
  world_step(grid2, grid1);
  print_grid(grid1);
}