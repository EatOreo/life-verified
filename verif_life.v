Require Import VST.floyd.proofauto.
Load "life_spec.v".

Lemma body_set_cell: semax_body Vprog Gprog f_set_cell set_cell_spec.
Proof.
  start_function.
  unfold gridrep.
  forward.
  unfold gridrep.
  (* entailer! works same here for this line but much slower *)
  go_lower. ent_iter. autorewrite with norm. 
  apply data_at_ext_derives; try reflexivity.
  do 3 rewrite upd_Znth_map.
  rewrite upd_grid_flat; auto.
Qed.

Lemma body_init: semax_body Vprog Gprog f_init_grid init_spec.
Proof.
   start_function.
   forward.
Admitted.
