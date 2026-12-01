Require Import VST.floyd.proofauto.
Load "life_model.v".
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs.  mk_varspecs prog. Defined.
Load "grid.v".

Definition alive_to_Z (alive : bool) : Z :=
  if alive then 42 (* '*' *) else 46 (* '.' *).

Definition gridrep
(sh : share) (rows cols : Z)
(g : grid) (p : val) : mpred :=
  data_at 
    sh 
    (tarray tschar (rows * cols))
    (map Vint (map Int.repr (map 
      alive_to_Z
      (concat (list_grid rows cols g))))
    )
    p.

Definition gridseg
(sh : share) (rows cols : Z)
(g : grid) (p : val) (n : nat) : mpred :=
  EX (rest : list val),
  data_at 
    sh 
    (tarray tschar (rows * cols))
    (map Vint (map Int.repr (
      (firstn n (map alive_to_Z (concat (list_grid rows cols g)))) 
    )) ++ rest)
    p.

Lemma gridseg_complete : forall (sh : share) (rows cols : Z)
  (g : grid) (p : val) (n : nat),
  0 < rows -> 0 < cols -> n = Z.to_nat (rows * cols) ->
  gridseg sh rows cols g p n |-- gridrep sh rows cols g p.
Proof.
  intros.
  unfold gridseg.
  Intros rest. 
  subst n.
  rewrite Zfirstn_exact_length.
  - unfold gridrep. 
    destruct rest.
    + rewrite app_nil_r. cancel.
    + eapply derives_trans.
      { apply data_at_local_facts. }
      apply prop_left. intros.
      exfalso.
      rewrite value_fits_eq in H1.
      simpl in H1.
      rewrite (unfold_reptype_elim _ (tarray tschar (rows * cols)) _ _ (JMeq_refl _)) in H1.
      destruct H1.
      rewrite Zlength_app, Zlength_map, Zlength_map, Zlength_map, Zlength_cons in H2.
      rewrite flat_grid_Zlength, Z.max_r in H2 by lia.
      unfold Z.succ in H2.
      destruct H2.
      pose proof (Zlength_nonneg rest).
      lia.
  - rewrite Zlength_map. rewrite flat_grid_Zlength; lia.
Qed.

#[export] Hint Resolve gridseg_complete : saturate_local.
    
Definition set_cell_spec : ident * funspec :=
(* This SPEC was defined by an inline clause in life.c *)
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
  SEP (gridrep sh rows cols (upd_grid g y x alive) p).
    
Definition init_spec : ident * funspec :=
(* This SPEC was defined by an inline clause in life.c *)
DECLARE _init_grid
WITH p: val, sh: share, rows: Z, cols: Z
PRE [ tptr tschar ]
  PROP  (writable_share sh; rows = 10; cols = 20)
  PARAMS (p)
  SEP (data_at_ sh (tarray tschar (rows * cols)) p)
POST [ tvoid ]
  PROP ()
  RETURN ()
  SEP (gridrep sh rows cols dead_grid p).


Definition neighbors_spec : ident * funspec :=
(* This SPEC was defined by an inline clause in life.c *)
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
  SEP (gridrep sh rows cols g p).

Definition world_step_spec : ident * funspec :=
(* This SPEC was defined by an inline clause in life.c *)
DECLARE _world_step
WITH sh_old: share, sh_new: share, rows: Z, cols: Z, p_old: val, p_new: val, g_old: grid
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
  EX g_new: grid,
  PROP (
    (* rules from https://en.wikipedia.org/wiki/Conway's_Game_of_Life#Rules *)
    forall (x y : Z), 0 <= x < cols -> 0 <= y < rows ->
      (* 1. Any live cell with fewer than two live neighbours dies, as if by underpopulation. *)
      (g_old y x = true /\ alive_neighbors rows cols g_old x y < 2 -> g_new y x = false)
      (* 2. Any live cell with two or three live neighbours lives on to the next generation. *)
      /\ (g_old y x = true /\ (alive_neighbors rows cols g_old x y = 2 \/ alive_neighbors rows cols g_old x y = 3) -> g_new y x = true)
      (* 3. Any live cell with more than three live neighbours dies, as if by overpopulation. *)
      /\ (g_old y x = true /\ alive_neighbors rows cols g_old x y > 3 -> g_new y x = false)
      (* 4. Any dead cell with exactly three live neighbours becomes a live cell, as if by reproduction. *)
      /\ (g_old y x = false /\ alive_neighbors rows cols g_old x y = 3 -> g_new y x = true)
  )
  RETURN ()
  SEP (
    gridrep sh_old rows cols g_old p_old;
    gridrep sh_new rows cols g_new p_new
  ).
    
Definition Gprog := [set_cell_spec; init_spec; neighbors_spec; world_step_spec].

(* The argument list is still a placeholder: replace it with the loop's
   own variables before the proofs in this file can be closed. *)
Definition init_grid_outer_loop_inv (p : val) (sh : share) (rows cols : Z) :=
(* This INV was defined by an inline clause in life.c *)
EX y : Z,
PROP (
  writable_share sh;
  rows = 10; cols = 20; 0 <= y <= rows
)
LOCAL (temp _grid p; temp _y (Vint (Int.repr y)))
SEP (gridseg sh rows cols dead_grid p (Z.to_nat (y*cols))).
(* The argument list is still a placeholder: replace it with the loop's
   own variables before the proofs in this file can be closed. *)
Definition init_grid_inner_loop_inv (p : val) (sh : share) (rows cols y : Z) :=
(* This INV was defined by an inline clause in life.c *)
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
SEP (gridseg sh rows cols dead_grid p (Z.to_nat (y*cols + x))).
(* The argument list is still a placeholder: replace it with the loop's
   own variables before the proofs in this file can be closed. *)
Definition neighbors_outer_inv (p : val) (sh : share) (rows cols : Z) (g : grid) (x y : Z) :=
(* This INV was defined by an inline clause in life.c *)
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
SEP (gridrep sh rows cols g p).
(* The argument list is still a placeholder: replace it with the loop's
   own variables before the proofs in this file can be closed. *)
Definition neighbors_inner_inv(p : val) (sh : share) (rows cols : Z) (g : grid) (x y yo count : Z) :=
(* This INV was defined by an inline clause in life.c *)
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
SEP (gridrep sh rows cols g p).
(* The argument list is still a placeholder: replace it with the loop's
   own variables before the proofs in this file can be closed. *)
Definition world_step_outer_inv (p_old p_new : val) (sh_old sh_new : share) (rows cols : Z) (g_old : grid) :=
(* This INV was defined by an inline clause in life.c *)
EX y : Z,
PROP (
  readable_share sh_old; writable_share sh_new;
  rows = 10; cols = 20; 0 <= y <= rows
)
LOCAL (
  temp _old p_old;
  temp _new p_new;
  temp _y (Vint (Int.repr y))
)
SEP (
  gridrep sh_old rows cols g_old p_old;
  gridseg sh_new rows cols (next_grid rows cols g_old) p_new (Z.to_nat (y*cols))
).
(* The argument list is still a placeholder: replace it with the loop's
   own variables before the proofs in this file can be closed. *)
Definition world_step_inner_inv (p_old p_new : val) (sh_old sh_new : share) (rows cols : Z) (g_old : grid) (y : Z) :=
(* This INV was defined by an inline clause in life.c *)
EX x : Z,
PROP (
  readable_share sh_old; writable_share sh_new;
  rows = 10; cols = 20;
  0 <= y < rows; 0 <= x <= cols
)
LOCAL (
  temp _old p_old;
  temp _new p_new;
  temp _y (Vint (Int.repr y));
  temp _x (Vint (Int.repr x))
)
SEP (
  gridrep sh_old rows cols g_old p_old;
  gridseg sh_new rows cols (next_grid rows cols g_old) p_new (Z.to_nat (y*cols + x))
).
