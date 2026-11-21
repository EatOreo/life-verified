Require Import VST.floyd.proofauto.
Load "life_model.v".
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs.  mk_varspecs prog. Defined.
Load "grid.v".

Definition alive_to_Z (alive : bool) : Z :=
  if alive then 42 (* '*' *) else 46 (* '.' *).

Definition gridrep
(sh : share) (rows cols: Z)
(g: grid) (p: val): mpred :=
  data_at 
    sh 
    (tarray tschar (rows * cols))
    (map Vint (map Int.repr (map 
      alive_to_Z
      (concat (list_grid rows cols g))))
    )
    p.
    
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
  PROP  (readable_share sh; rows = 10; cols = 20)
  PARAMS (p)
  SEP   (data_at_ sh (tarray tschar (rows * cols)) p)
POST [ tvoid ]
  PROP ()
  RETURN ()
  SEP   (gridrep sh rows cols (fun y => fun x => false) p).
    
Definition Gprog := [set_cell_spec; init_spec].
