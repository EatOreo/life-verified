Require Import VST.floyd.proofauto.
Require Import Stdlib.Lists.List.

Example ex_upto : upto 3 = [0; 1; 2].
Proof. compute. reflexivity. Qed.

(* column number to cell (true = alive, false = dead) *)
Definition row := Z -> bool.

Definition list_row (cols : Z) (r : row) : list bool :=
  map r (upto (Z.to_nat cols)).

Example ex_list_row : 
  list_row 3 (fun c => c =? 1)
  = [false; true; false].
Proof. compute. reflexivity. Qed.

Lemma list_row_len : forall (cols : Z) (r : row), 
  List.length (list_row cols r) = Z.to_nat cols.
Proof.
  intros.
  destruct cols.
  - compute. reflexivity.
  - unfold list_row. simpl.
    set (x := PosDef.Pos.to_nat p).
    rewrite list_length_map.
    apply upto_length.
  - simpl. reflexivity.
Qed.

Lemma same_row_in_scope: forall (r1 r2 : row) (cols : Z),
  (forall (x : Z), 0 <= x < cols -> r1 x = r2 x) ->
  list_row cols r1 = list_row cols r2.
Proof.
  intros.
  unfold list_row.
  apply map_ext_in.
  intros. 
  apply In_upto in H0.
  rewrite Z2Nat.id in H0; try lia.
  apply H in H0. apply H0.
Qed.

(* row number to row, y -> x -> cell*)
Definition grid := Z -> row.

(* how the grid is layed out in 2-dimensions *)
Definition list_grid (rows cols : Z) (g : grid): list (list bool) :=
  map (list_row cols) (map g (upto (Z.to_nat rows))).

Example ex_list_grid1 : 
  list_grid 2 2 (fun _ => fun _ => false) = [
    [false; false];
    [false; false]].
Proof. compute. reflexivity. Qed.

Example ex_list_grid2 : 
  list_grid 2 3 (fun y => fun x => x =? 1) = [
    [false; true; false];
    [false; true; false]].
Proof. compute. reflexivity. Qed.

Lemma znth_row : forall (g : grid) (rows cols : Z) (y : Z),
  0 <= y < rows 
  -> Znth y (list_grid rows cols g) = list_row cols (g y).
Proof.
  intros.
  unfold list_grid.
  rewrite Znth_map.
  - rewrite Znth_map.
    + rewrite Znth_upto.
      * reflexivity.
      * lia.
    + rewrite Zlength_upto.
      rewrite Z2Nat.id; lia.
  - rewrite Zlength_map.
    rewrite Zlength_upto.
    rewrite Z2Nat.id; lia.
Qed.

Lemma list_grid_indexing : forall (rows cols : Z) (g : grid) (x y : Z) (alive : bool),
  0 <= x < cols -> 0 <= y < rows -> g y x = alive ->
  Znth x (Znth y (list_grid rows cols g)) = alive.
Proof.
  intros.
  rewrite znth_row by auto.
  unfold list_row.
  rewrite Znth_map.
  - rewrite Znth_upto; auto; try lia.
  - rewrite Zlength_upto.
    rewrite Z2Nat.id; lia.
Qed.

Lemma flat_lists : forall (lgrid : list (list bool)) (rows cols : Z) (y : Z),
  Zlength lgrid = rows ->
  0 <= y < rows -> 0 < cols -> 
  (forall r, In r lgrid -> Zlength r = cols) ->
  sublist (y*cols) (y*cols + cols) (concat lgrid) = Znth y lgrid.
Proof.
  intros lgrid.
  induction lgrid; intros.
  - rewrite Zlength_nil in H. lia.
  - assert (Zlength a = cols). { apply H2. simpl. left. reflexivity. }
    destruct y; try lia; simpl.
    + rewrite Z.mul_0_l. rewrite Z.add_0_l. 
      rewrite Znth_0_cons.
      rewrite sublist0_app1 by lia.
      rewrite sublist_firstn.
      rewrite Zlength_correct in H3. rewrite <- H3.
      rewrite Nat2Z.id by lia.
      rewrite firstn_exact_length.
      reflexivity.
    + rewrite Znth_pos_cons by lia. 
      rewrite <- (IHlgrid (rows-1) cols ((Z.pos p)-1)); auto; try lia.
      * rewrite sublist_app2 by nia. 
        rewrite H3. rewrite Z.add_simpl_r. list_solve.
      * list_solve.
      * intros. apply H2. simpl. right. apply H4.
Qed.

Lemma flattened_indexing : forall (lgrid : list (list bool)) (rows cols : Z) (x y : Z),
  Zlength lgrid = rows -> (forall r, In r lgrid -> Zlength r = cols) ->
  0 <= x < cols -> 0 <= y < rows ->
  Znth (y * cols + x) (concat lgrid) = Znth x (Znth y lgrid).
Proof.
  intros.
  rewrite <- (flat_lists lgrid rows cols y); auto; try lia.
  rewrite Znth_sublist; try lia.
  - rewrite Z.add_comm. reflexivity.
  - apply Zmult_gt_0_le_0_compat; lia.
Qed.

Lemma row_exists : forall (g : grid) (rows cols : Z) (r : list bool),
  In r (list_grid rows cols g) -> (exists y, r = list_row cols (g y)).
Proof.
  intros.
  unfold list_grid in H.
  apply in_map_iff in H.
  destruct H. destruct H.
  apply in_map_iff in H0.
  destruct H0. destruct H0.
  exists x0.
  rewrite <- H.
  rewrite <- H0.
  reflexivity.
Qed.

Lemma flat_grid_Zlength : forall (g : grid) (rows cols : Z),
  0 < cols -> 0 < rows ->
  Zlength (concat (list_grid rows cols g)) = rows * cols.
Proof.
  intros.
  apply Zlength_concat'.
  - unfold list_grid. do 2 rewrite Zlength_map.
    rewrite Zlength_upto. apply Z2Nat.id. lia.
  - apply Forall_forall. intros.
    apply row_exists in H1. destruct H1.
    rewrite H1. rewrite Zlength_correct. 
    rewrite list_row_len. apply Z2Nat.id. lia.
Qed.

Lemma flat_grid_indexing: forall (g : grid) (rows cols: Z) (x y : Z),
  0 <= x < cols -> 0 <= y < rows ->
  Znth (y * cols + x) (concat (list_grid rows cols g)) 
  = g y x.
Proof.
  intros.
  rewrite (flattened_indexing (list_grid rows cols g) rows cols x y); auto.
  - rewrite <- (list_grid_indexing rows cols g x y); auto; try lia.
  - unfold list_grid. do 2 rewrite Zlength_map. rewrite Zlength_upto. lia.
  - intros. apply row_exists in H1. destruct H1.
    rewrite H1. unfold list_row. rewrite Zlength_map. rewrite Zlength_upto. lia.
Qed.

Lemma same_grid_in_scope: forall (g1 g2 : grid) (rows cols : Z),
  (forall (x y : Z), 0 <= x < cols ->
  0 <= y < rows -> g1 y x = g2 y x) ->
  list_grid rows cols g1 = list_grid rows cols g2.
Proof.
  intros.
  unfold list_grid.
  do 2 rewrite map_map.
  apply map_ext_in.
  intros.
  apply same_row_in_scope.
  intros. apply H; try lia.
  apply In_upto in H0; lia.
Qed.

Definition upd_row (r : row) (x' : Z) (alive : bool) : row := 
  fun (x : Z) => if (Z.eqb x' x) then alive else r x.

Lemma upd_row_same: forall (r : row) (x : Z) (alive : bool),
  (upd_row r x alive) x = alive.
Proof.
  intros.
  unfold upd_row.
  rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma upd_row_diff: forall (r : row) (x' : Z) (alive : bool),
  (forall (x : Z), Z.eqb x' x = false -> 
  r x = (upd_row r x' alive) x).
Proof.
  intros.
  unfold upd_row.
  rewrite H. reflexivity.
Qed.

Lemma upd_row_list: forall (cols : Z) (r : row) (x : Z) (alive : bool),
  0 <= x < cols ->
  list_row cols (upd_row r x alive) = upd_Znth x (list_row cols r) alive.
Proof.
  intros.
  unfold list_row.
  rewrite upd_Znth_eq.
  - rewrite length_map. rewrite upto_length.
    apply map_ext_in.
    intros.
    destruct (Z.eq_dec a x); unfold upd_row.
    + rewrite e. rewrite Z.eqb_refl. reflexivity.
    + apply In_upto in H0.
      apply Z.eqb_neq in n. rewrite Z.eqb_sym.
      rewrite n. rewrite Znth_map.
      * rewrite Znth_upto; auto.
      * rewrite Zlength_upto. apply H0.
  - rewrite Zlength_map. rewrite Zlength_upto. lia.
Qed.

Definition upd_grid (g : grid) (y' x' : Z) (alive : bool) : grid :=
  fun (y : Z) => if (Z.eqb y' y) then upd_row (g y) x' alive else g y.

Lemma upd_grid_same: forall (g : grid) (y x : Z) (alive : bool),
  (upd_grid g y x alive) y x = alive.
Proof. 
  intros.
  unfold upd_grid.
  rewrite Z.eqb_refl.
  apply upd_row_same.
Qed.

Lemma upd_grid_diff: forall (g : grid) (y' x' : Z) (alive : bool),
  (forall (x y : Z), Z.eqb x' x = false \/ Z.eqb y' y = false -> 
  g y x = (upd_grid g y' x' alive) y x).
Proof.
  intros. destruct H; unfold upd_grid.  
  - destruct (y' =? y); try auto.
    apply upd_row_diff. apply H.
  - rewrite H. reflexivity.
Qed.

Lemma grid_xy_exists: forall (i : Z) (rows cols : Z),
  0 < cols -> 0 <= i < rows * cols -> 
  (exists (y x : Z), y * cols + x = i /\ 0 <= x < cols /\ 0 <= y < rows).
Proof.
  intros.
  exists (i / cols), (i mod cols).
  split.
  - rewrite Z.mul_comm. symmetry. apply Z.div_mod. lia.
  - split.
    + apply Z.mod_pos_bound. apply H.
    + split.
      * apply Z.div_pos; lia.
      * apply Z.div_lt_upper_bound.
        -- lia.
        -- rewrite Z.mul_comm. lia.
Qed.

Lemma upd_grid_flat: forall (rows cols: Z) (g : grid) (x y : Z) (alive: bool),
  0 <= x < cols -> 0 <= y < rows ->
  concat (list_grid rows cols (upd_grid g y x alive))
  = upd_Znth (y * cols + x) (concat (list_grid rows cols g)) alive.
Proof.
  intros.
  apply Znth_eq_ext.
  - rewrite Zlength_upd_Znth.
    do 2 rewrite flat_grid_Zlength by lia.
    reflexivity.
  - intros.
    destruct (Z.eq_dec i (y * cols + x)).
    + subst i.
      rewrite Znth_upd_Znth_same; try lia.
      * rewrite flat_grid_indexing; try lia.
        apply upd_grid_same.
      * rewrite flat_grid_Zlength by lia.
        rewrite flat_grid_Zlength in H1 by lia.
        lia.
    + rewrite Znth_upd_Znth_diff by lia.
      rewrite flat_grid_Zlength in H1 by lia.
      assert (0 < cols) by lia.
      apply (grid_xy_exists i rows cols) in H2; try lia.
      destruct H2 as [y'], H2 as [x']. do 1 destruct H2. 
      destruct H3. subst i.
      rewrite flat_grid_indexing by lia.
      rewrite <- upd_grid_diff by lia.
      rewrite flat_grid_indexing by lia.
      reflexivity.
Qed.

Definition dead_row : row := (fun x => false).

Lemma dead_row_list_false : forall (cols : Z),
  list_row cols dead_row = repeat false (Z.to_nat (cols)).
Proof.
  intros.
  unfold list_row. unfold dead_row.
  rewrite map_const. rewrite upto_length.
  reflexivity.
Qed.

Definition dead_grid : grid := (fun y => dead_row).

Lemma concat_repeat_repeat : forall (A : Type) (x : A) (n k : nat),
  concat (repeat (repeat x k) n) = repeat x (n * k).
Proof.
  intros. 
  induction n; simpl.
  - reflexivity.
  - rewrite IHn, <- repeat_app.
  reflexivity.
Qed.

Lemma ZtoNat_mul : forall (a b : Z),
  0 <= a -> Z.to_nat (a * b) = (Z.to_nat a * Z.to_nat b)%nat.
Proof.
  intros a b Ha; destruct (Z_le_gt_dec 0 b) as [Hb|Hb]; [apply Z2Nat.inj_mul; lia|].
  lia.
Qed.

Lemma dead_grid_flat_list_false : forall (rows cols : Z),
  0 <= rows ->
  concat (list_grid rows cols dead_grid) = repeat false (Z.to_nat (rows*cols)).
Proof.
  intros rows cols Hrows.
  unfold list_grid. unfold dead_grid.
  rewrite map_const. rewrite upto_length.
  rewrite map_repeat. rewrite dead_row_list_false.
  rewrite concat_repeat_repeat.
  f_equal. lia.
Qed.


(* is (x,y) inside the grid, not out of bounds? *)
Definition in_grid (rows cols : Z) (x y : Z) : bool :=
  andb (andb (0 <=? x) (x <? cols)) (andb (0 <=? y) (y <? rows)).

Definition is_alive (rows cols : Z) (g : grid) (x y : Z) : bool :=
  andb (in_grid rows cols x y) (g y x).

Definition neighbor_offsets : list (Z * Z) := [
  (-1,-1);(0,-1);(1,-1);
  (-1, 0);(0, 0);(1, 0);
  (-1, 1);(0, 1);(1, 1)
].

Definition cell_neighbors (rows cols : Z) (g : grid) (x y : Z) : list bool :=
  map (fun p => let '(dx, dy) := p in 
      andb (negb (andb (dx =? 0) (dy =? 0))) (is_alive rows cols g (x+dx) (y+dy))
    )
    neighbor_offsets.

(* for the first n neighbors (out of 9) how many are alive? *)
Fixpoint alive_neighbors_n_of_9 (rows cols : Z) (g : grid) (x y : Z) (n : nat) : Z :=
  match n with O => 0 
  | S k => 
    alive_neighbors_n_of_9 rows cols g x y k
    + if (nth k (cell_neighbors rows cols g x y) false) then 1 else 0
  end.

Definition alive_neighbors (rows cols : Z) (g : grid) (x y : Z) : Z :=
  alive_neighbors_n_of_9 rows cols g x y 9.

Example ex_alive_neighbors : alive_neighbors 3 3 (fun y => fun x => x =? 1) 1 1 = 2.
Proof. compute. reflexivity. Qed.


Definition neighbor_offsets_check : list (Z * Z) := [
  (-1,-1);(0,-1);(1,-1);
  (-1, 0);       (1, 0);
  (-1, 1);(0, 1);(1, 1)
].

(* another implementation of the neighbors computation to check correctness *)
Definition neighbors_check (rows cols : Z) (g : grid) (x y : Z) : Z :=
  fold_right
    (fun '(xo, yo) count =>
      count + (if Znth (x + xo) (Znth (y + yo) (list_grid rows cols g)) then 1 else 0))
    0
    neighbor_offsets_check.

(* AI generated proof below *)
Theorem neighbors_check_same: forall (rows cols : Z) (g : grid) (x y : Z),
  alive_neighbors rows cols g x y = neighbors_check rows cols g x y.
Proof.
  intros rows cols g x y.
  (* every cell of the 3x3 window: the C loop's alive test agrees with the
     model's list_grid lookup, also outside the grid *)
  assert (Hcell : forall xo yo : Z,
            is_alive rows cols g xo yo = Znth xo (Znth yo (list_grid rows cols g))).
  { intros xo yo.
    assert (Hiff : forall a b : Z, in_grid rows cols a b = true <->
                                0 <= a < cols /\ 0 <= b < rows).
    { intros a b. unfold in_grid. repeat rewrite andb_true_iff.
      repeat rewrite Z.leb_le. repeat rewrite Z.ltb_lt. tauto. }
    assert (HZn : forall (i : Z) (r : list bool), i < 0 -> Znth i r = false).
    { intros i r Hi. unfold Znth. destruct (Z_lt_dec i 0); auto. lia. }
    assert (HZnL : forall (i : Z) (l : list (list bool)), i < 0 -> Znth i l = nil).
    { intros i l Hi. unfold Znth. destruct (Z_lt_dec i 0); auto. lia. }
    assert (HZnBig : forall (i : Z) (r : list bool), Zlength r <= i -> Znth i r = false).
    { intros i r Hi. unfold Znth. destruct (Z_lt_dec i 0); auto.
      apply nth_overflow. apply Nat2Z.inj_le. rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct. lia. }
    assert (HZnBigL : forall (i : Z) (l : list (list bool)), Zlength l <= i -> Znth i l = nil).
    { intros i l Hi. unfold Znth. destruct (Z_lt_dec i 0); auto.
      apply nth_overflow. apply Nat2Z.inj_le. rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct. lia. }
    assert (HZnNil : forall i : Z, Znth i (nil : list bool) = false).
    { intros i. unfold Znth. destruct (Z_lt_dec i 0); auto.
      destruct (Z.to_nat i); reflexivity. }
    assert (HZnNilL : forall i : Z, Znth i (nil : list (list bool)) = nil).
    { intros i. unfold Znth. destruct (Z_lt_dec i 0); auto.
      destruct (Z.to_nat i); reflexivity. }
    unfold is_alive.
    destruct (in_grid rows cols xo yo) eqn:E.
    - apply Hiff in E. destruct E as [Hx Hy]. cbn.
      symmetry. eapply list_grid_indexing; eauto.
    - cbn.
      assert (Hn : ~(0 <= xo < cols /\ 0 <= yo < rows)).
      { intro HP. apply Hiff in HP. rewrite E in HP. discriminate. }
      destruct (Z_lt_ge_dec yo 0) as [Hy | Hy].
      + rewrite HZnL by lia. symmetry. apply HZnNil.
      + apply Z.ge_le in Hy.
        destruct (Z_lt_ge_dec yo rows) as [Hy' | Hy'].
        * rewrite znth_row by lia.
          destruct (Z_lt_ge_dec xo 0) as [Hx | Hx].
          -- symmetry. apply HZn. lia.
          -- apply Z.ge_le in Hx.
             assert (Hd : xo < 0 \/ cols <= xo \/ yo < 0 \/ rows <= yo) by lia.
             assert (Hcx : cols <= xo) by lia.
             destruct (Z_lt_ge_dec 0 cols) as [Hcols | Hcols].
             ++ assert (Hlen : Zlength (list_row cols (g yo)) = cols).
                { rewrite Zlength_correct, list_row_len.
                  assert (H2 : Z.of_nat (Z.to_nat cols) = cols) by (apply Z2Nat.id; lia).
                  rewrite H2. reflexivity. }
                symmetry. apply HZnBig. lia.
             ++ apply Z.ge_le in Hcols.
                assert (Hr : list_row cols (g yo) = nil).
                { destruct cols.
                  - reflexivity.
                  - exfalso. lia.
                  - reflexivity. }
                rewrite Hr. symmetry. apply HZnNil.
        * apply Z.ge_le in Hy'.
          destruct (Z_lt_ge_dec 0 rows) as [Hrows | Hrows].
          -- assert (Hlen : Zlength (list_grid rows cols g) = rows).
             { unfold list_grid. do 2 rewrite Zlength_map. rewrite Zlength_upto.
               assert (H2 : Z.of_nat (Z.to_nat rows) = rows) by (apply Z2Nat.id; lia).
               rewrite H2. reflexivity. }
             rewrite (HZnBigL yo (list_grid rows cols g)) by lia.
             symmetry. apply HZnNil.
          -- apply Z.ge_le in Hrows.
             assert (Hg : list_grid rows cols g = nil).
             { destruct rows.
               - reflexivity.
               - exfalso. lia.
               - reflexivity. }
             rewrite Hg. symmetry. rewrite HZnNilL. apply HZnNil. }
  (* the C loop visits the 3x3 window row major, skipping the centre, which is
     exactly the 8 offsets that neighbors_check folds over *)
  unfold alive_neighbors.
  cbn.
  unfold cell_neighbors, neighbor_offsets.
  cbn.
  unfold neighbors_check, neighbor_offsets_check.
  cbn.
  rewrite !Hcell.
  ring.
Qed.

Lemma alive_neighbors_succ : forall rows cols (g : grid) x y n,
  alive_neighbors_n_of_9 rows cols g x y (S n)
  = alive_neighbors_n_of_9 rows cols g x y n
    + (if nth n (cell_neighbors rows cols g x y) false then 1 else 0).
Proof. reflexivity. Qed.

Lemma alive_neighbors_le : forall rows cols (g : grid) x y n,
  0 <= alive_neighbors_n_of_9 rows cols g x y n <= Z.of_nat n.
Proof.
  intros rows cols g x y n. induction n.
  - cbn. lia.
  - rewrite alive_neighbors_succ.
    destruct (nth n (cell_neighbors rows cols g x y) false); cbn; lia.
Qed.

Lemma cell_neighbors_nth : forall rows cols (g : grid) x y xo yo,
  x - 1 <= xo <= x + 1 -> y - 1 <= yo <= y + 1 ->
  nth (3 * Z.to_nat (yo - (y - 1)) + Z.to_nat (xo - (x - 1))) (cell_neighbors rows cols g x y) false
  = andb (negb (andb (xo =? x) (yo =? y))) (is_alive rows cols g xo yo).
Proof.
  intros rows cols g x y xo yo Hx Hy.
  assert (Hi : (Z.to_nat (yo - (y - 1)) = 0%nat /\ yo = y + -1) \/
               (Z.to_nat (yo - (y - 1)) = 1%nat /\ yo = y + 0) \/
               (Z.to_nat (yo - (y - 1)) = 2%nat /\ yo = y + 1)) by lia.
  assert (Hj : (Z.to_nat (xo - (x - 1)) = 0%nat /\ xo = x + -1) \/
               (Z.to_nat (xo - (x - 1)) = 1%nat /\ xo = x + 0) \/
               (Z.to_nat (xo - (x - 1)) = 2%nat /\ xo = x + 1)) by lia.
  destruct Hi as [[-> ->]|[[-> ->]|[-> ->]]];
  destruct Hj as [[-> ->]|[[-> ->]|[-> ->]]];
  unfold cell_neighbors, neighbor_offsets; simpl;
  repeat match goal with |- context [?a =? ?b] =>
    (replace (a =? b) with true by lia) || (replace (a =? b) with false by lia) end;
  reflexivity.
Qed.

(* the grid after one step of the game of life *)
Definition next_grid (rows cols : Z) (g : grid) : grid :=
  fun y x =>
    let n := alive_neighbors rows cols g x y in
    if g y x then orb (n =? 2) (n =? 3) else n =? 3.

