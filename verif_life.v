Require Import VST.floyd.proofauto.
Load "life_spec.v".

Lemma body_set_cell: semax_body Vprog Gprog f_set_cell set_cell_spec.
Proof.
  start_function.
  unfold gridrep.
  forward.
  (* the spec fixes the dimensions: [rows = 10], [cols = 20] *)
  subst rows. subst cols.
  unfold gridrep.
  (* the stored char is [Int.sign_ext 8] of the 0/1 value *)
  assert (Hse : Int.sign_ext 8 (Int.repr (if state then 1 else 0))
              = Int.repr (if state then 1 else 0))
    by (destruct state; reflexivity).
  rewrite Hse.
  (* push the [Znth] update through the two [map]s, then use [update_grid_flat] *)
  assert (Hlist :
    map Vint (map Int.repr (map (fun alive : bool => if alive then 1 else 0)
               (flatten_grid 10 20 (update_grid g x y state))))
    = map Vint (upd_Znth (y * 20 + x)
        (map Int.repr (map (fun alive : bool => if alive then 1 else 0)
                         (flatten_grid 10 20 g)))
        (Int.repr (if state then 1 else 0)))).
  { rewrite update_grid_flat by lia.
    rewrite <- upd_Znth_map.
    cbn beta.
    rewrite !upd_Znth_map.
    reflexivity. }
  rewrite Hlist.
  rewrite upd_Znth_map.
  entailer!.
Qed.

Lemma body_init: semax_body Vprog Gprog f_init_grid init_spec.
Proof.
   start_function.
   forward.
Admitted.
