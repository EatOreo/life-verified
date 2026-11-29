Require Import VST.floyd.proofauto.
Load "life_spec.v".

Lemma body_set_cell: semax_body Vprog Gprog f_set_cell set_cell_spec.
Proof.
  start_function.
  unfold gridrep.
  forward.
  unfold gridrep.
  (* entailer! works same for line below but much slower *)
  go_lower. ent_iter. autorewrite with norm. 
  apply data_at_ext_derives; try reflexivity.
  do 3 rewrite upd_Znth_map.
  rewrite upd_grid_flat; auto.
Qed.

Lemma body_init: semax_body Vprog Gprog f_init_grid init_spec.
Proof.
  start_function.
  forward.
  forward_while (init_grid_outer_loop_inv p sh rows cols).
  - Exists 0. rewrite Z.mul_0_l. entailer!. unfold gridseg. 
    simpl. rewrite data_at__tarray. 
    Exists (Zrepeat (default_val tschar) 200). cancel.
  - entailer!.
  - clear H2 H3. forward.
    forward_while (init_grid_inner_loop_inv p sh rows cols y).
    + Exists 0. entailer!. cancel.
    + entailer!.
    + (* grid[y*COLS + x] = DEAD *)
      clear H3 H5 H4 H2. unfold gridseg. Intros rest. 
      forward.
      forward.
      Exists (x+1). entailer!.
      unfold gridseg. Exists (List.tail rest). 
      apply data_at_data_at_cancel.
      repeat rewrite <- firstn_map in *.
      fold gridrep.
      set (G := map Vint (map Int.repr (map alive_to_Z 
        (concat (list_grid 10 20 dead_grid))))) in *.
      assert (G = repeat (Vint (Int.repr (alive_to_Z false))) 200). {
        unfold G.
        rewrite dead_grid_flat_list_false by lia.
        do 3 rewrite map_repeat.
        f_equal.
      }
      destruct rest.
      * exfalso. clear H4.
        rewrite Zlength_upd_Znth, app_nil_r, Zlength_length in H3; try lia.
        pose proof (firstn_le_length (Z.to_nat (y * 20 + x)) G).
        lia.
      * rewrite upd_Znth_char.
        -- simpl.
          assert (Vint (Int.repr 46) :: rest = [Vint (Int.repr 46)] ++ rest) by list_solve.
          rewrite H0.
          rewrite app_assoc.
          rewrite (app_inv_tail_iff rest _ _).
          assert ([Vint (Int.repr 46)] = firstn 1 (skipn (Z.to_nat (y * 20 + x)) G)). {
            rewrite <- (firstn_1_skipn _ _ (Vint (Int.repr (alive_to_Z false)))).
            - unfold G.
              rewrite dead_grid_flat_list_false by lia.
              do 3 rewrite map_repeat.
              rewrite nth_repeat. reflexivity.
            - unfold G. do 3 rewrite length_map. 
              Search (Z.to_nat _ < Z.to_nat _).
              rewrite <- ZtoNat_Zlength. 
              rewrite flat_grid_Zlength; lia.
          }
          rewrite H5.
          rewrite sublist.firstn_app. f_equal. lia.
        -- rewrite Zlength_firstn. unfold G.
          rewrite dead_grid_flat_list_false by lia.
          do 3 rewrite map_repeat.
          rewrite Zlength_repeat; lia.
      + forward. entailer!.
        Exists (y + 1).
        entailer!.
        assert (y*20+x = (y+1)*20) by lia.
        rewrite H.
        cancel.
      - forward. assert (y = 10) by lia.
        entailer!. apply gridseg_complete; lia.
Qed.

Lemma body_neighbors: semax_body Vprog Gprog f_neighbors neighbors_spec.
Proof.
  start_function.
  forward.
  forward.
  forward_while (neighbors_outer_inv p sh rows cols g x y).
  - unfold neighbors_outer_inv. Exists (y-1). Exists 0.
    entailer!. unfold alive_neighbors_n_of_9. assert (y - 1 - (y - 1) = 0) by lia.
    rewrite H. assert ((3 * Z.to_nat 0)%nat = O) by lia. rewrite H0. reflexivity.
  - entailer!.
  - forward_if (temp _t'4 (Vint (Int.repr (if (0 <=? yo) then (if (yo <? 10) then 1 else 0) else 0)))).
    + forward. entailer!. unfold bool2val. do 2 f_equal. unfold zlt.
      destruct (0 <=? yo) eqn:yoge.
      * destruct (yo <? 10) eqn:yole.
        -- apply Z.ltb_lt in yole.
          destruct (Z_lt_dec yo 10); [reflexivity | lia].
        -- apply Z.ltb_nlt in yole.
          destruct (Z_lt_dec yo 10); [contradiction | reflexivity].
      * exfalso. lia.
    + forward. entailer!.
      destruct (0 <=? yo) eqn:yoge.
      * exfalso. lia.
      * reflexivity.
    + forward_if True.
      * forward.
        forward_while (neighbors_inner_inv p sh rows cols g x y yo count).
        -- unfold neighbors_inner_inv. Exists (x-1). entailer!. f_equal. lia.
        -- entailer!.
        -- forward_if (temp _t'1 (Vint (Int.repr (if (0 <=? xo) then (if (xo <? 20) then 1 else 0) else 0)))).
          ++ forward. entailer!.
            unfold bool2val. do 2 f_equal. unfold zlt.
            destruct (0 <=? xo) eqn:xoge.
            ** destruct (yo <? 20) eqn:xole.
              --- apply Z.ltb_lt in xole.
                destruct (Z_lt_dec xo 20).
                +++ simpl. assert (xo <? 20 = true) by lia. rewrite H. reflexivity.
                +++ simpl. assert (xo <? 20 = false) by lia. rewrite H. reflexivity.
              --- exfalso. lia.
            ** exfalso. lia.
          ++ forward. entailer!. 
            destruct (0 <=? xo) eqn:xoge.
            ** exfalso. lia.
            ** reflexivity.
          ++ forward_if True.
            ** forward_if (temp _t'3 (Vint (Int.repr (if (xo =? x) then (if (yo =? y) then 1 else 0) else 0)))).
              --- forward. entailer!. unfold bool2val. do 2 f_equal. rewrite Z.eqb_refl.
                destruct (Int.eq (Int.repr yo) (Int.repr y)) eqn:yyo.
                +++ apply int_eq_e in yyo. apply repr_inj_unsigned in yyo; try rep_lia.
                  *** replace (yo =? y) with true by lia. simpl. reflexivity.
                  *** destruct (0 <=? yo) eqn:yoge.
                    ---- rep_lia.
                    ---- exfalso. lia.
                +++ apply int_eq_false_e in yyo. apply repr_neq_e in yyo; try rep_lia.
                  replace (yo =? y) with false by lia. simpl. reflexivity.
              --- forward. entailer!. replace (xo =? x) with false; try reflexivity; try lia.
              --- forward. entailer!.
            ** forward.
              entailer!.
            **