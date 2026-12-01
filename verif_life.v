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
    + forward_if (PROP () LOCAL (temp _grid p; temp _x (Vint (Int.repr x)); temp _y (Vint (Int.repr y)); temp _yo (Vint (Int.repr yo));
                temp _count (Vint (Int.repr (alive_neighbors_n_of_9 rows cols g x y (3 * Z.to_nat (yo - (y - 1) + 1))))))
                SEP (gridrep sh rows cols g p)).
      * forward.
        forward_while (neighbors_inner_inv p sh rows cols g x y yo count).
        -- unfold neighbors_inner_inv. Exists (x-1). Exists count. entailer!. f_equal. lia.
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
          ++ clear H3 H4 H8 H9 H10. 
            forward_if (temp _t'2 (Vint (Int.repr (if 0 <=? xo then if xo <? 20 then (if (xo =? x) then (if (yo =? y) then 0 else 1) else 1) else 0 else 0)))).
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
              --- forward. entailer!. rewrite negb_involutive. 
                assert (0 <=? xo = true /\ xo <? 20 = true). {
                  destruct (0 <=? xo).
                  - destruct (xo <? 20).
                    + auto.
                    + contradiction.
                  - contradiction.
                }
                destruct H. rewrite H. rewrite H0.
                destruct (xo =? x).
                +++ destruct (yo =? y); reflexivity.
                +++ reflexivity.
            ** forward.
              entailer!.
              assert (0 <=? xo = false \/ xo <? 20 = false). {
                  destruct (0 <=? xo).
                  - destruct (xo <? 20).
                    + discriminate H3.
                    + right. reflexivity.
                  - left. reflexivity.
              }
              destruct H.
              --- rewrite H. reflexivity.
              --- rewrite H. destruct (0 <=? xo); reflexivity.
            ** forward_if (temp _count (Vint (Int.repr (alive_neighbors_n_of_9 10 20 g x y (3 * Z.to_nat (yo - (y - 1)) + Z.to_nat (xo - (x - 1) + 1)))))).
              --- unfold gridrep.
                assert (0 <=? xo = true /\ xo <? 20 = true /\ 0 <=? yo = true /\ yo <? 10 = true). {
                  destruct (0 <=? xo).
                  - destruct (xo <? 20).
                    + destruct (0 <=? yo).
                      * destruct (yo <? 10).
                        -- auto.
                        -- contradiction.
                      * contradiction.
                    + contradiction.
                  - contradiction.
                }
                assert (0 <= yo * 20 + xo < Zlength (map Int.repr (map alive_to_Z (concat (list_grid rows cols g))))). {
                  split.
                  - lia.
                  - do 2 rewrite Zlength_map. rewrite flat_grid_Zlength; lia.
                }
                assert ((0 <= yo * 20 + xo < Zlength (map alive_to_Z (concat (list_grid rows cols g))))). {
                  split.
                  - lia.
                  - rewrite Zlength_map. rewrite flat_grid_Zlength; lia.
                }
                forward.
                +++ entailer!.
                  rewrite Znth_map by (rewrite flat_grid_Zlength; lia).
                  rewrite flat_grid_indexing by lia.
                  destruct (g yo xo); cbn; rewrite Int.signed_repr by rep_lia; lia.
                +++ forward_if (temp _count (Vint (Int.repr (alive_neighbors_n_of_9 10 20 g x y (3 * Z.to_nat (yo - (y - 1)) + Z.to_nat (xo - (x - 1) + 1)))))).
                  *** forward. (* AI generated from here *)
                    ---- entailer!.
                      assert (0 <= alive_neighbors_n_of_9 10 20 g x y
                          (3 * Z.to_nat (yo - (y - 1)) + Z.to_nat (xo - (x - 1))) <= 8). { 
                        pose proof (alive_neighbors_le 10 20 g x y
                          (3 * Z.to_nat (yo - (y - 1)) + Z.to_nat (xo - (x - 1)))).
                        split; lia.
                      }
                      rewrite Int.signed_repr by rep_lia.
                      rewrite Int.signed_repr by rep_lia.
                      rep_lia.
                    ---- entailer!. f_equal. f_equal.
                      assert (g yo xo = true). { 
                        rewrite Znth_map in H10 by (rewrite flat_grid_Zlength; lia).
                        rewrite flat_grid_indexing in H10 by lia.
                        destruct (g yo xo); [reflexivity|].
                        unfold alive_to_Z in H10. apply repr_inj_unsigned in H10; rep_lia.
                      }
                      destruct H4 as (A & B & C & D).
                      rewrite A, B in H3'.
                      rewrite Z2Nat.inj_add, Nat.add_assoc, Nat.add_1_r by lia.
                      rewrite alive_neighbors_succ, cell_neighbors_nth by lia.
                      unfold is_alive, in_grid. rewrite A, B, C, D, H.
                      destruct (xo =? x), (yo =? y); simpl in H3' |- *; first [reflexivity | lia].
                  *** forward. entailer!. f_equal. f_equal.
                    assert (g yo xo = false). { 
                      rewrite Znth_map in H10 by (rewrite flat_grid_Zlength; lia).
                      rewrite flat_grid_indexing in H10 by lia.
                      destruct (g yo xo); [exfalso; apply H10; reflexivity | reflexivity].
                    }
                    rewrite Z2Nat.inj_add, Nat.add_assoc, Nat.add_1_r by lia.
                    rewrite alive_neighbors_succ, cell_neighbors_nth by lia.
                    unfold is_alive. rewrite H, !andb_false_r. simpl. lia.
                  *** entailer!.
              --- forward. entailer!. f_equal. f_equal.
                rewrite Z2Nat.inj_add, Nat.add_assoc, Nat.add_1_r by lia.
                rewrite alive_neighbors_succ, cell_neighbors_nth by lia.
                unfold is_alive, in_grid.
                destruct (0 <=? xo), (xo <? 20), (xo =? x), (yo =? y); simpl in H3 |- *;
                  first [lia | exfalso; apply Int.one_not_zero; exact H3].
              --- forward.
                Exists (xo + 1, alive_neighbors_n_of_9 10 20 g x y (3 * Z.to_nat (yo - (y - 1)) + Z.to_nat (xo - (x - 1) + 1))).
                entailer!.
                split; [lia|].
                replace (xo + 1 - (x - 1)) with (xo - (x - 1) + 1) by lia. reflexivity.
        -- forward. entailer!. f_equal. f_equal. f_equal. lia.
      * forward. entailer!. f_equal. f_equal.
        assert (Hrow : andb (0 <=? yo) (yo <? 10) = false). {
          destruct (0 <=? yo), (yo <? 10); try reflexivity.
          exfalso. apply Int.one_not_zero. exact H7.
        }
        pose proof (cell_neighbors_nth 10 20 g x y (x - 1) yo ltac:(lia) ltac:(lia)) as N0.
        pose proof (cell_neighbors_nth 10 20 g x y x yo ltac:(lia) ltac:(lia)) as N1.
        pose proof (cell_neighbors_nth 10 20 g x y (x + 1) yo ltac:(lia) ltac:(lia)) as N2.
        unfold is_alive, in_grid in N0, N1, N2.
        rewrite Hrow, andb_false_r, andb_false_l, andb_false_r in N0, N1, N2.
        replace (3 * Z.to_nat (yo - (y - 1) + 1))%nat
          with (S (S (S (3 * Z.to_nat (yo - (y - 1)))))) by lia.
        replace (3 * Z.to_nat (yo - (y - 1)) + Z.to_nat (x - 1 - (x - 1)))%nat
          with (3 * Z.to_nat (yo - (y - 1)))%nat in N0 by lia.
        replace (3 * Z.to_nat (yo - (y - 1)) + Z.to_nat (x - (x - 1)))%nat
          with (S (3 * Z.to_nat (yo - (y - 1)))) in N1 by lia.
        replace (3 * Z.to_nat (yo - (y - 1)) + Z.to_nat (x + 1 - (x - 1)))%nat
          with (S (S (3 * Z.to_nat (yo - (y - 1))))) in N2 by lia.
        rewrite !alive_neighbors_succ, N0, N1, N2. simpl. lia.
      * forward.
        Exists (yo + 1, alive_neighbors_n_of_9 rows cols g x y (3 * Z.to_nat (yo - (y - 1) + 1))).
        entailer!.
        split; [lia|].
        replace (yo + 1 - (y - 1)) with (yo - (y - 1) + 1) by lia. reflexivity.
  - forward. entailer!.
    unfold alive_neighbors. replace (yo - (y - 1)) with 3 by lia. reflexivity.
Qed.

Lemma Znth_flat_alive : forall rows cols (g : grid) x y,
  0 <= x < cols -> 0 <= y < rows ->
  Znth (y * cols + x) (map alive_to_Z (concat (list_grid rows cols g))) = alive_to_Z (g y x).
Proof.
  intros.
  rewrite Znth_map by (rewrite flat_grid_Zlength; nia).
  rewrite flat_grid_indexing; auto.
Qed.

Lemma alive_to_Z_true : forall b,
  Int.repr (alive_to_Z b) = Int.repr 42 -> b = true.
Proof.
  intros [|] H; [reflexivity|].
  unfold alive_to_Z in H. apply repr_inj_unsigned in H; rep_lia.
Qed.

Lemma alive_to_Z_false : forall b,
  Int.repr (alive_to_Z b) <> Int.repr 42 -> b = false.
Proof.
  intros [|] H; [exfalso; apply H; reflexivity | reflexivity].
Qed.

Lemma gridseg_upd : forall sh rows cols (g : grid) p k rest v,
  0 < rows -> 0 < cols -> 0 <= k < rows * cols ->
  v = Znth k (map alive_to_Z (concat (list_grid rows cols g))) ->
  data_at sh (tarray tschar (rows * cols))
    (upd_Znth k (map Vint (map Int.repr
      (firstn (Z.to_nat k) (map alive_to_Z (concat (list_grid rows cols g))))) ++ rest)
      (Vint (Int.repr v))) p
  |-- gridseg sh rows cols g p (Z.to_nat (k + 1)).
Proof.
  intros.
  saturate_local.
  unfold gridseg. Exists (tl rest).
  set (L := map alive_to_Z (concat (list_grid rows cols g))) in *.
  assert (HL : Zlength L = rows * cols) by (unfold L; rewrite Zlength_map, flat_grid_Zlength; lia).
  rewrite <- !sublist_firstn in *.
  destruct rest as [| r rest'].
  - exfalso. rewrite app_nil_r in H4. list_solve.
  - simpl tl. apply derives_refl'. f_equal. subst v. list_solve.
Qed.

Lemma body_world_step: semax_body Vprog Gprog f_world_step world_step_spec.
Proof.
  start_function.
  subst rows cols.
  forward.
  forward_while (world_step_outer_inv p_old p_new sh_old sh_new 10 20 g_old).
  - Exists 0. rewrite Z.mul_0_l. entailer!. unfold gridseg.
    simpl. rewrite data_at__tarray.
    Exists (Zrepeat (default_val tschar) 200). cancel.
  - entailer!.
  - forward.
    forward_while (world_step_inner_inv p_old p_new sh_old sh_new 10 20 g_old y).
    + Exists 0. entailer!. cancel.
    + entailer!.
    + forward_call (sh_old, 10, 20, p_old, g_old, x, y).
      unfold gridrep, gridseg. Intros rest.
      assert (0 <= y * 20 + x < Zlength (map Int.repr (map alive_to_Z (concat (list_grid 10 20 g_old))))).
      { do 2 rewrite Zlength_map. rewrite flat_grid_Zlength; lia. }
      assert (0 <= y * 20 + x < Zlength (map alive_to_Z (concat (list_grid 10 20 g_old)))).
      { rewrite Zlength_map. rewrite flat_grid_Zlength; lia. }
      forward.
      { rewrite Znth_flat_alive by lia. entailer!.
        destruct (g_old y x); cbn; rewrite Int.signed_repr by rep_lia; lia. }
      rewrite Znth_flat_alive by lia.
      pose proof (alive_neighbors_le 10 20 g_old x y 9) as Hn.
      change (alive_neighbors_n_of_9 10 20 g_old x y 9) with (alive_neighbors 10 20 g_old x y) in Hn.
      forward_if (PROP () LOCAL (temp _old p_old; temp _new p_new; temp _y (Vint (Int.repr y)); temp _x (Vint (Int.repr x)))
                  SEP (gridrep sh_old 10 20 g_old p_old;
                       gridseg sh_new 10 20 (next_grid 10 20 g_old) p_new (Z.to_nat (y * 20 + x + 1)))).
      * forward_if (temp _t'2 (Vint (Int.repr (if orb (alive_neighbors 10 20 g_old x y =? 2) (alive_neighbors 10 20 g_old x y =? 3) then 1 else 0)))).
        -- forward. entailer!. rewrite H13. reflexivity.
        -- forward. entailer!.
           set (n := alive_neighbors 10 20 g_old x y) in *.
           unfold bool2val. destruct (zeq n 3).
           ++ rewrite e. reflexivity.
           ++ replace (n =? 2) with false by lia. replace (n =? 3) with false by lia. reflexivity.
        -- forward_if.
           ++ forward. unfold gridrep. entailer!.
              apply gridseg_upd; try lia.
              rewrite Znth_flat_alive by lia. unfold next_grid.
              rewrite (alive_to_Z_true _ H12).
              destruct (orb _ _); [reflexivity | exfalso; apply H13'; reflexivity].
           ++ forward. unfold gridrep. entailer!.
              apply gridseg_upd; try lia.
              rewrite Znth_flat_alive by lia. unfold next_grid.
              rewrite (alive_to_Z_true _ H12).
              destruct (orb _ _); [exfalso; apply Int.one_not_zero; exact H13 | reflexivity].
      * forward_if.
        -- forward. unfold gridrep. entailer!.
           apply gridseg_upd; try lia.
           rewrite Znth_flat_alive by lia. unfold next_grid.
           rewrite (alive_to_Z_false _ H12), H13. reflexivity.
        -- forward. unfold gridrep. entailer!.
           apply gridseg_upd; try lia.
           rewrite Znth_flat_alive by lia. unfold next_grid.
           rewrite (alive_to_Z_false _ H12).
           replace (alive_neighbors 10 20 g_old x y =? 3) with false by lia. reflexivity.
      * forward. Exists (x + 1). entailer!.
        replace (y * 20 + (x + 1)) with (y * 20 + x + 1) by lia. cancel.
    + forward. Exists (y + 1). entailer!.
      replace ((y + 1) * 20) with (y * 20 + x) by lia. cancel.
  - forward. Exists (next_grid 10 20 g_old). entailer!.
    + intros cx Hcx cy Hcy. unfold next_grid. cbv zeta.
      set (n := alive_neighbors 10 20 g_old cx cy).
      destruct (g_old cy cx); repeat split; intros [Hg Hc]; try discriminate;
        destruct (n =? 2) eqn:E2, (n =? 3) eqn:E3; simpl; auto; lia.
    + apply gridseg_complete; lia.
Qed.
