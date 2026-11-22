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