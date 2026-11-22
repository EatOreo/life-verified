From Coq Require Import String List ZArith.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Module Info.
  Definition version := "3.17".
  Definition build_number := "".
  Definition build_tag := "".
  Definition build_branch := "".
  Definition arch := "aarch64".
  Definition model := "default".
  Definition abi := "apple".
  Definition bitsize := 64.
  Definition big_endian := false.
  Definition source_file := "life.c".
  Definition normalized := true.
End Info.

Definition ___builtin_annot : ident := $"__builtin_annot".
Definition ___builtin_annot_intval : ident := $"__builtin_annot_intval".
Definition ___builtin_bswap : ident := $"__builtin_bswap".
Definition ___builtin_bswap16 : ident := $"__builtin_bswap16".
Definition ___builtin_bswap32 : ident := $"__builtin_bswap32".
Definition ___builtin_bswap64 : ident := $"__builtin_bswap64".
Definition ___builtin_cls : ident := $"__builtin_cls".
Definition ___builtin_clsl : ident := $"__builtin_clsl".
Definition ___builtin_clsll : ident := $"__builtin_clsll".
Definition ___builtin_clz : ident := $"__builtin_clz".
Definition ___builtin_clzl : ident := $"__builtin_clzl".
Definition ___builtin_clzll : ident := $"__builtin_clzll".
Definition ___builtin_ctz : ident := $"__builtin_ctz".
Definition ___builtin_ctzl : ident := $"__builtin_ctzl".
Definition ___builtin_ctzll : ident := $"__builtin_ctzll".
Definition ___builtin_debug : ident := $"__builtin_debug".
Definition ___builtin_expect : ident := $"__builtin_expect".
Definition ___builtin_fabs : ident := $"__builtin_fabs".
Definition ___builtin_fabsf : ident := $"__builtin_fabsf".
Definition ___builtin_fmadd : ident := $"__builtin_fmadd".
Definition ___builtin_fmax : ident := $"__builtin_fmax".
Definition ___builtin_fmin : ident := $"__builtin_fmin".
Definition ___builtin_fmsub : ident := $"__builtin_fmsub".
Definition ___builtin_fnmadd : ident := $"__builtin_fnmadd".
Definition ___builtin_fnmsub : ident := $"__builtin_fnmsub".
Definition ___builtin_fsqrt : ident := $"__builtin_fsqrt".
Definition ___builtin_membar : ident := $"__builtin_membar".
Definition ___builtin_memcpy_aligned : ident := $"__builtin_memcpy_aligned".
Definition ___builtin_sel : ident := $"__builtin_sel".
Definition ___builtin_sqrt : ident := $"__builtin_sqrt".
Definition ___builtin_unreachable : ident := $"__builtin_unreachable".
Definition ___builtin_va_arg : ident := $"__builtin_va_arg".
Definition ___builtin_va_copy : ident := $"__builtin_va_copy".
Definition ___builtin_va_end : ident := $"__builtin_va_end".
Definition ___builtin_va_start : ident := $"__builtin_va_start".
Definition ___compcert_i64_dtos : ident := $"__compcert_i64_dtos".
Definition ___compcert_i64_dtou : ident := $"__compcert_i64_dtou".
Definition ___compcert_i64_sar : ident := $"__compcert_i64_sar".
Definition ___compcert_i64_sdiv : ident := $"__compcert_i64_sdiv".
Definition ___compcert_i64_shl : ident := $"__compcert_i64_shl".
Definition ___compcert_i64_shr : ident := $"__compcert_i64_shr".
Definition ___compcert_i64_smod : ident := $"__compcert_i64_smod".
Definition ___compcert_i64_smulh : ident := $"__compcert_i64_smulh".
Definition ___compcert_i64_stod : ident := $"__compcert_i64_stod".
Definition ___compcert_i64_stof : ident := $"__compcert_i64_stof".
Definition ___compcert_i64_udiv : ident := $"__compcert_i64_udiv".
Definition ___compcert_i64_umod : ident := $"__compcert_i64_umod".
Definition ___compcert_i64_umulh : ident := $"__compcert_i64_umulh".
Definition ___compcert_i64_utod : ident := $"__compcert_i64_utod".
Definition ___compcert_i64_utof : ident := $"__compcert_i64_utof".
Definition ___compcert_va_composite : ident := $"__compcert_va_composite".
Definition ___compcert_va_float64 : ident := $"__compcert_va_float64".
Definition ___compcert_va_int32 : ident := $"__compcert_va_int32".
Definition ___compcert_va_int64 : ident := $"__compcert_va_int64".
Definition ___stringlit_1 : ident := $"__stringlit_1".
Definition _cell_state : ident := $"cell_state".
Definition _count : ident := $"count".
Definition _get_cell : ident := $"get_cell".
Definition _grid : ident := $"grid".
Definition _grid1 : ident := $"grid1".
Definition _grid2 : ident := $"grid2".
Definition _init_grid : ident := $"init_grid".
Definition _main : ident := $"main".
Definition _n : ident := $"n".
Definition _neighbors : ident := $"neighbors".
Definition _new : ident := $"new".
Definition _old : ident := $"old".
Definition _print_grid : ident := $"print_grid".
Definition _printf : ident := $"printf".
Definition _putchar : ident := $"putchar".
Definition _set_cell : ident := $"set_cell".
Definition _world_step : ident := $"world_step".
Definition _x : ident := $"x".
Definition _xo : ident := $"xo".
Definition _y : ident := $"y".
Definition _yo : ident := $"yo".
Definition _t'1 : ident := 128%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.

Definition v___stringlit_1 := {|
  gvar_info := (tarray tschar 2);
  gvar_init := (Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition f_get_cell := {|
  fn_return := tschar;
  fn_callconv := cc_default;
  fn_params := ((_grid, (tptr tschar)) :: (_x, tint) :: (_y, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tschar) :: nil);
  fn_body :=
(Ssequence
  (Sset _t'1
    (Ederef
      (Ebinop Oadd (Etempvar _grid (tptr tschar))
        (Ebinop Oadd
          (Ebinop Omul (Etempvar _y tint) (Econst_int (Int.repr 20) tint)
            tint) (Etempvar _x tint) tint) (tptr tschar)) tschar))
  (Sreturn (Some (Etempvar _t'1 tschar))))
|}.

Definition f_set_cell := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_grid, (tptr tschar)) :: (_x, tint) :: (_y, tint) ::
                (_cell_state, tschar) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sassign
  (Ederef
    (Ebinop Oadd (Etempvar _grid (tptr tschar))
      (Ebinop Oadd
        (Ebinop Omul (Etempvar _y tint) (Econst_int (Int.repr 20) tint) tint)
        (Etempvar _x tint) tint) (tptr tschar)) tschar)
  (Etempvar _cell_state tschar))
|}.

Definition f_init_grid := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_grid, (tptr tschar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_y, tint) :: (_x, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _y (Econst_int (Int.repr 0) tint))
  (Swhile
    (Ebinop Olt (Etempvar _y tint) (Econst_int (Int.repr 10) tint) tint)
    (Ssequence
      (Sset _x (Econst_int (Int.repr 0) tint))
      (Ssequence
        (Swhile
          (Ebinop Olt (Etempvar _x tint) (Econst_int (Int.repr 20) tint)
            tint)
          (Ssequence
            (Sassign
              (Ederef
                (Ebinop Oadd (Etempvar _grid (tptr tschar))
                  (Ebinop Oadd
                    (Ebinop Omul (Etempvar _y tint)
                      (Econst_int (Int.repr 20) tint) tint)
                    (Etempvar _x tint) tint) (tptr tschar)) tschar)
              (Econst_int (Int.repr 46) tint))
            (Sset _x
              (Ebinop Oadd (Etempvar _x tint) (Econst_int (Int.repr 1) tint)
                tint))))
        (Sset _y
          (Ebinop Oadd (Etempvar _y tint) (Econst_int (Int.repr 1) tint)
            tint))))))
|}.

Definition f_neighbors := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_grid, (tptr tschar)) :: (_x, tint) :: (_y, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_count, tint) :: (_yo, tint) :: (_xo, tint) ::
               (_t'6, tschar) :: (_t'5, tint) :: (_t'4, tint) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _count (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Ssequence
      (Ssequence
        (Sifthenelse (Ebinop Ogt (Econst_int (Int.repr 0) tint)
                       (Ebinop Osub (Etempvar _y tint)
                         (Econst_int (Int.repr 1) tint) tint) tint)
          (Sset _t'1 (Ecast (Econst_int (Int.repr 0) tint) tint))
          (Sset _t'1
            (Ecast
              (Ebinop Osub (Etempvar _y tint) (Econst_int (Int.repr 1) tint)
                tint) tint)))
        (Sset _yo (Etempvar _t'1 tint)))
      (Sloop
        (Ssequence
          (Ssequence
            (Sifthenelse (Ebinop Olt
                           (Ebinop Osub (Econst_int (Int.repr 10) tint)
                             (Econst_int (Int.repr 1) tint) tint)
                           (Ebinop Oadd (Etempvar _y tint)
                             (Econst_int (Int.repr 1) tint) tint) tint)
              (Sset _t'2
                (Ecast
                  (Ebinop Osub (Econst_int (Int.repr 10) tint)
                    (Econst_int (Int.repr 1) tint) tint) tint))
              (Sset _t'2
                (Ecast
                  (Ebinop Oadd (Etempvar _y tint)
                    (Econst_int (Int.repr 1) tint) tint) tint)))
            (Sifthenelse (Ebinop Ole (Etempvar _yo tint) (Etempvar _t'2 tint)
                           tint)
              Sskip
              Sbreak))
          (Ssequence
            (Ssequence
              (Sifthenelse (Ebinop Ogt (Econst_int (Int.repr 0) tint)
                             (Ebinop Osub (Etempvar _x tint)
                               (Econst_int (Int.repr 1) tint) tint) tint)
                (Sset _t'3 (Ecast (Econst_int (Int.repr 0) tint) tint))
                (Sset _t'3
                  (Ecast
                    (Ebinop Osub (Etempvar _x tint)
                      (Econst_int (Int.repr 1) tint) tint) tint)))
              (Sset _xo (Etempvar _t'3 tint)))
            (Sloop
              (Ssequence
                (Ssequence
                  (Sifthenelse (Ebinop Olt
                                 (Ebinop Osub (Econst_int (Int.repr 20) tint)
                                   (Econst_int (Int.repr 1) tint) tint)
                                 (Ebinop Oadd (Etempvar _x tint)
                                   (Econst_int (Int.repr 1) tint) tint) tint)
                    (Sset _t'4
                      (Ecast
                        (Ebinop Osub (Econst_int (Int.repr 20) tint)
                          (Econst_int (Int.repr 1) tint) tint) tint))
                    (Sset _t'4
                      (Ecast
                        (Ebinop Oadd (Etempvar _x tint)
                          (Econst_int (Int.repr 1) tint) tint) tint)))
                  (Sifthenelse (Ebinop Ole (Etempvar _xo tint)
                                 (Etempvar _t'4 tint) tint)
                    Sskip
                    Sbreak))
                (Ssequence
                  (Ssequence
                    (Sifthenelse (Ebinop Oeq (Etempvar _xo tint)
                                   (Etempvar _x tint) tint)
                      (Sset _t'5
                        (Ecast
                          (Ebinop Oeq (Etempvar _yo tint) (Etempvar _y tint)
                            tint) tbool))
                      (Sset _t'5 (Econst_int (Int.repr 0) tint)))
                    (Sifthenelse (Etempvar _t'5 tint) Scontinue Sskip))
                  (Ssequence
                    (Scall (Some _t'6)
                      (Evar _get_cell (Tfunction
                                        ((tptr tschar) :: tint :: tint ::
                                         nil) tschar cc_default))
                      ((Etempvar _grid (tptr tschar)) ::
                       (Etempvar _xo tint) :: (Etempvar _yo tint) :: nil))
                    (Sifthenelse (Ebinop Oeq (Etempvar _t'6 tschar)
                                   (Econst_int (Int.repr 42) tint) tint)
                      (Sset _count
                        (Ebinop Oadd (Etempvar _count tint)
                          (Econst_int (Int.repr 1) tint) tint))
                      Sskip))))
              (Sset _xo
                (Ebinop Oadd (Etempvar _xo tint)
                  (Econst_int (Int.repr 1) tint) tint)))))
        (Sset _yo
          (Ebinop Oadd (Etempvar _yo tint) (Econst_int (Int.repr 1) tint)
            tint))))
    (Sreturn (Some (Etempvar _count tint)))))
|}.

Definition f_world_step := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_old, (tptr tschar)) :: (_new, (tptr tschar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_y, tint) :: (_x, tint) :: (_n, tint) :: (_t'3, tschar) ::
               (_t'2, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _y (Econst_int (Int.repr 0) tint))
  (Sloop
    (Ssequence
      (Sifthenelse (Ebinop Olt (Etempvar _y tint)
                     (Econst_int (Int.repr 10) tint) tint)
        Sskip
        Sbreak)
      (Ssequence
        (Sset _x (Econst_int (Int.repr 0) tint))
        (Sloop
          (Ssequence
            (Sifthenelse (Ebinop Olt (Etempvar _x tint)
                           (Econst_int (Int.repr 20) tint) tint)
              Sskip
              Sbreak)
            (Ssequence
              (Ssequence
                (Scall (Some _t'1)
                  (Evar _neighbors (Tfunction
                                     ((tptr tschar) :: tint :: tint :: nil)
                                     tint cc_default))
                  ((Etempvar _old (tptr tschar)) :: (Etempvar _x tint) ::
                   (Etempvar _y tint) :: nil))
                (Sset _n (Etempvar _t'1 tint)))
              (Ssequence
                (Scall (Some _t'3)
                  (Evar _get_cell (Tfunction
                                    ((tptr tschar) :: tint :: tint :: nil)
                                    tschar cc_default))
                  ((Etempvar _old (tptr tschar)) :: (Etempvar _x tint) ::
                   (Etempvar _y tint) :: nil))
                (Sifthenelse (Ebinop Oeq (Etempvar _t'3 tschar)
                               (Econst_int (Int.repr 42) tint) tint)
                  (Ssequence
                    (Sifthenelse (Ebinop Oeq (Etempvar _n tint)
                                   (Econst_int (Int.repr 2) tint) tint)
                      (Sset _t'2 (Econst_int (Int.repr 1) tint))
                      (Sset _t'2
                        (Ecast
                          (Ebinop Oeq (Etempvar _n tint)
                            (Econst_int (Int.repr 3) tint) tint) tbool)))
                    (Sifthenelse (Etempvar _t'2 tint)
                      (Scall None
                        (Evar _set_cell (Tfunction
                                          ((tptr tschar) :: tint :: tint ::
                                           tschar :: nil) tvoid cc_default))
                        ((Etempvar _new (tptr tschar)) ::
                         (Etempvar _x tint) :: (Etempvar _y tint) ::
                         (Econst_int (Int.repr 42) tint) :: nil))
                      (Scall None
                        (Evar _set_cell (Tfunction
                                          ((tptr tschar) :: tint :: tint ::
                                           tschar :: nil) tvoid cc_default))
                        ((Etempvar _new (tptr tschar)) ::
                         (Etempvar _x tint) :: (Etempvar _y tint) ::
                         (Econst_int (Int.repr 46) tint) :: nil))))
                  (Sifthenelse (Ebinop Oeq (Etempvar _n tint)
                                 (Econst_int (Int.repr 3) tint) tint)
                    (Scall None
                      (Evar _set_cell (Tfunction
                                        ((tptr tschar) :: tint :: tint ::
                                         tschar :: nil) tvoid cc_default))
                      ((Etempvar _new (tptr tschar)) :: (Etempvar _x tint) ::
                       (Etempvar _y tint) ::
                       (Econst_int (Int.repr 42) tint) :: nil))
                    (Scall None
                      (Evar _set_cell (Tfunction
                                        ((tptr tschar) :: tint :: tint ::
                                         tschar :: nil) tvoid cc_default))
                      ((Etempvar _new (tptr tschar)) :: (Etempvar _x tint) ::
                       (Etempvar _y tint) ::
                       (Econst_int (Int.repr 46) tint) :: nil)))))))
          (Sset _x
            (Ebinop Oadd (Etempvar _x tint) (Econst_int (Int.repr 1) tint)
              tint)))))
    (Sset _y
      (Ebinop Oadd (Etempvar _y tint) (Econst_int (Int.repr 1) tint) tint))))
|}.

Definition f_print_grid := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_grid, (tptr tschar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_y, tint) :: (_x, tint) :: (_t'1, tschar) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _y (Econst_int (Int.repr 0) tint))
    (Sloop
      (Ssequence
        (Sifthenelse (Ebinop Olt (Etempvar _y tint)
                       (Econst_int (Int.repr 10) tint) tint)
          Sskip
          Sbreak)
        (Ssequence
          (Ssequence
            (Sset _x (Econst_int (Int.repr 0) tint))
            (Sloop
              (Ssequence
                (Sifthenelse (Ebinop Olt (Etempvar _x tint)
                               (Econst_int (Int.repr 20) tint) tint)
                  Sskip
                  Sbreak)
                (Ssequence
                  (Scall (Some _t'1)
                    (Evar _get_cell (Tfunction
                                      ((tptr tschar) :: tint :: tint :: nil)
                                      tschar cc_default))
                    ((Etempvar _grid (tptr tschar)) :: (Etempvar _x tint) ::
                     (Etempvar _y tint) :: nil))
                  (Scall None
                    (Evar _putchar (Tfunction (tint :: nil) tint cc_default))
                    ((Etempvar _t'1 tschar) :: nil))))
              (Sset _x
                (Ebinop Oadd (Etempvar _x tint)
                  (Econst_int (Int.repr 1) tint) tint))))
          (Scall None
            (Evar _printf (Tfunction ((tptr tschar) :: nil) tint
                            {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
            ((Evar ___stringlit_1 (tarray tschar 2)) :: nil))))
      (Sset _y
        (Ebinop Oadd (Etempvar _y tint) (Econst_int (Int.repr 1) tint) tint))))
  (Scall None
    (Evar _printf (Tfunction ((tptr tschar) :: nil) tint
                    {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
    ((Evar ___stringlit_1 (tarray tschar 2)) :: nil)))
|}.

Definition f_main := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := ((_grid1, (tarray tschar 200)) ::
              (_grid2, (tarray tschar 200)) :: nil);
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Ssequence
    (Scall None
      (Evar _init_grid (Tfunction ((tptr tschar) :: nil) tvoid cc_default))
      ((Evar _grid1 (tarray tschar 200)) :: nil))
    (Ssequence
      (Scall None
        (Evar _set_cell (Tfunction
                          ((tptr tschar) :: tint :: tint :: tschar :: nil)
                          tvoid cc_default))
        ((Evar _grid1 (tarray tschar 200)) ::
         (Econst_int (Int.repr 9) tint) :: (Econst_int (Int.repr 4) tint) ::
         (Econst_int (Int.repr 42) tint) :: nil))
      (Ssequence
        (Scall None
          (Evar _set_cell (Tfunction
                            ((tptr tschar) :: tint :: tint :: tschar :: nil)
                            tvoid cc_default))
          ((Evar _grid1 (tarray tschar 200)) ::
           (Econst_int (Int.repr 9) tint) ::
           (Econst_int (Int.repr 5) tint) ::
           (Econst_int (Int.repr 42) tint) :: nil))
        (Ssequence
          (Scall None
            (Evar _set_cell (Tfunction
                              ((tptr tschar) :: tint :: tint :: tschar ::
                               nil) tvoid cc_default))
            ((Evar _grid1 (tarray tschar 200)) ::
             (Econst_int (Int.repr 9) tint) ::
             (Econst_int (Int.repr 6) tint) ::
             (Econst_int (Int.repr 42) tint) :: nil))
          (Ssequence
            (Scall None
              (Evar _set_cell (Tfunction
                                ((tptr tschar) :: tint :: tint :: tschar ::
                                 nil) tvoid cc_default))
              ((Evar _grid1 (tarray tschar 200)) ::
               (Econst_int (Int.repr 8) tint) ::
               (Econst_int (Int.repr 3) tint) ::
               (Econst_int (Int.repr 42) tint) :: nil))
            (Ssequence
              (Scall None
                (Evar _set_cell (Tfunction
                                  ((tptr tschar) :: tint :: tint :: tschar ::
                                   nil) tvoid cc_default))
                ((Evar _grid1 (tarray tschar 200)) ::
                 (Econst_int (Int.repr 8) tint) ::
                 (Econst_int (Int.repr 4) tint) ::
                 (Econst_int (Int.repr 42) tint) :: nil))
              (Ssequence
                (Scall None
                  (Evar _set_cell (Tfunction
                                    ((tptr tschar) :: tint :: tint ::
                                     tschar :: nil) tvoid cc_default))
                  ((Evar _grid1 (tarray tschar 200)) ::
                   (Econst_int (Int.repr 8) tint) ::
                   (Econst_int (Int.repr 5) tint) ::
                   (Econst_int (Int.repr 42) tint) :: nil))
                (Ssequence
                  (Scall None
                    (Evar _print_grid (Tfunction ((tptr tschar) :: nil) tvoid
                                        cc_default))
                    ((Evar _grid1 (tarray tschar 200)) :: nil))
                  (Ssequence
                    (Scall None
                      (Evar _world_step (Tfunction
                                          ((tptr tschar) :: (tptr tschar) ::
                                           nil) tvoid cc_default))
                      ((Evar _grid1 (tarray tschar 200)) ::
                       (Evar _grid2 (tarray tschar 200)) :: nil))
                    (Ssequence
                      (Scall None
                        (Evar _print_grid (Tfunction ((tptr tschar) :: nil)
                                            tvoid cc_default))
                        ((Evar _grid2 (tarray tschar 200)) :: nil))
                      (Ssequence
                        (Scall None
                          (Evar _world_step (Tfunction
                                              ((tptr tschar) ::
                                               (tptr tschar) :: nil) tvoid
                                              cc_default))
                          ((Evar _grid2 (tarray tschar 200)) ::
                           (Evar _grid1 (tarray tschar 200)) :: nil))
                        (Scall None
                          (Evar _print_grid (Tfunction ((tptr tschar) :: nil)
                                              tvoid cc_default))
                          ((Evar _grid1 (tarray tschar 200)) :: nil)))))))))))))
  (Sreturn (Some (Econst_int (Int.repr 0) tint))))
|}.

Definition composites : list composite_definition :=
nil.

Definition global_definitions : list (ident * globdef fundef type) :=
((___compcert_va_int32,
   Gfun(External (EF_runtime "__compcert_va_int32"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tvoid) :: nil) tuint cc_default)) ::
 (___compcert_va_int64,
   Gfun(External (EF_runtime "__compcert_va_int64"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr tvoid) :: nil) tulong cc_default)) ::
 (___compcert_va_float64,
   Gfun(External (EF_runtime "__compcert_va_float64"
                   (mksignature (AST.Xptr :: nil) AST.Xfloat cc_default))
     ((tptr tvoid) :: nil) tdouble cc_default)) ::
 (___compcert_va_composite,
   Gfun(External (EF_runtime "__compcert_va_composite"
                   (mksignature (AST.Xptr :: AST.Xlong :: nil) AST.Xptr
                     cc_default)) ((tptr tvoid) :: tulong :: nil)
     (tptr tvoid) cc_default)) ::
 (___compcert_i64_dtos,
   Gfun(External (EF_runtime "__compcert_i64_dtos"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tlong cc_default)) ::
 (___compcert_i64_dtou,
   Gfun(External (EF_runtime "__compcert_i64_dtou"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tulong cc_default)) ::
 (___compcert_i64_stod,
   Gfun(External (EF_runtime "__compcert_i64_stod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tlong :: nil) tdouble cc_default)) ::
 (___compcert_i64_utod,
   Gfun(External (EF_runtime "__compcert_i64_utod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tulong :: nil) tdouble cc_default)) ::
 (___compcert_i64_stof,
   Gfun(External (EF_runtime "__compcert_i64_stof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tlong :: nil) tfloat cc_default)) ::
 (___compcert_i64_utof,
   Gfun(External (EF_runtime "__compcert_i64_utof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tulong :: nil) tfloat cc_default)) ::
 (___compcert_i64_sdiv,
   Gfun(External (EF_runtime "__compcert_i64_sdiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_udiv,
   Gfun(External (EF_runtime "__compcert_i64_udiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_smod,
   Gfun(External (EF_runtime "__compcert_i64_smod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umod,
   Gfun(External (EF_runtime "__compcert_i64_umod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_shl,
   Gfun(External (EF_runtime "__compcert_i64_shl"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_shr,
   Gfun(External (EF_runtime "__compcert_i64_shr"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tulong :: tint :: nil) tulong cc_default)) ::
 (___compcert_i64_sar,
   Gfun(External (EF_runtime "__compcert_i64_sar"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_smulh,
   Gfun(External (EF_runtime "__compcert_i64_smulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umulh,
   Gfun(External (EF_runtime "__compcert_i64_umulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) :: (___stringlit_1, Gvar v___stringlit_1) ::
 (___builtin_bswap64,
   Gfun(External (EF_builtin "__builtin_bswap64"
                   (mksignature (AST.Xlong :: nil) AST.Xlong cc_default))
     (tulong :: nil) tulong cc_default)) ::
 (___builtin_bswap,
   Gfun(External (EF_builtin "__builtin_bswap"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap32,
   Gfun(External (EF_builtin "__builtin_bswap32"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap16,
   Gfun(External (EF_builtin "__builtin_bswap16"
                   (mksignature (AST.Xint16unsigned :: nil)
                     AST.Xint16unsigned cc_default)) (tushort :: nil) tushort
     cc_default)) ::
 (___builtin_clz,
   Gfun(External (EF_builtin "__builtin_clz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_clzl,
   Gfun(External (EF_builtin "__builtin_clzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_clzll,
   Gfun(External (EF_builtin "__builtin_clzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctz,
   Gfun(External (EF_builtin "__builtin_ctz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_ctzl,
   Gfun(External (EF_builtin "__builtin_ctzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctzll,
   Gfun(External (EF_builtin "__builtin_ctzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_fabs,
   Gfun(External (EF_builtin "__builtin_fabs"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fabsf,
   Gfun(External (EF_builtin "__builtin_fabsf"
                   (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
     (tfloat :: nil) tfloat cc_default)) ::
 (___builtin_fsqrt,
   Gfun(External (EF_builtin "__builtin_fsqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_sqrt,
   Gfun(External (EF_builtin "__builtin_sqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_memcpy_aligned,
   Gfun(External (EF_builtin "__builtin_memcpy_aligned"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xlong :: AST.Xlong :: nil)
                     AST.Xvoid cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: tulong :: nil) tvoid
     cc_default)) ::
 (___builtin_sel,
   Gfun(External (EF_builtin "__builtin_sel"
                   (mksignature (AST.Xbool :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tbool :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot,
   Gfun(External (EF_builtin "__builtin_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot_intval,
   Gfun(External (EF_builtin "__builtin_annot_intval"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default)) ((tptr tschar) :: tint :: nil) tint
     cc_default)) ::
 (___builtin_membar,
   Gfun(External (EF_builtin "__builtin_membar"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_va_start,
   Gfun(External (EF_builtin "__builtin_va_start"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_va_arg,
   Gfun(External (EF_builtin "__builtin_va_arg"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_va_copy,
   Gfun(External (EF_builtin "__builtin_va_copy"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
     cc_default)) ::
 (___builtin_va_end,
   Gfun(External (EF_builtin "__builtin_va_end"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_unreachable,
   Gfun(External (EF_builtin "__builtin_unreachable"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_expect,
   Gfun(External (EF_builtin "__builtin_expect"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___builtin_cls,
   Gfun(External (EF_builtin "__builtin_cls"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tint :: nil) tint cc_default)) ::
 (___builtin_clsl,
   Gfun(External (EF_builtin "__builtin_clsl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tlong :: nil) tint cc_default)) ::
 (___builtin_clsll,
   Gfun(External (EF_builtin "__builtin_clsll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tlong :: nil) tint cc_default)) ::
 (___builtin_fmadd,
   Gfun(External (EF_builtin "__builtin_fmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmsub,
   Gfun(External (EF_builtin "__builtin_fmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmadd,
   Gfun(External (EF_builtin "__builtin_fnmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmsub,
   Gfun(External (EF_builtin "__builtin_fnmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmax,
   Gfun(External (EF_builtin "__builtin_fmax"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmin,
   Gfun(External (EF_builtin "__builtin_fmin"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_debug,
   Gfun(External (EF_external "__builtin_debug"
                   (mksignature (AST.Xint :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tint :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (_printf,
   Gfun(External (EF_external "printf"
                   (mksignature (AST.Xptr :: nil) AST.Xint
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tint
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (_putchar,
   Gfun(External (EF_external "putchar"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tint :: nil) tint cc_default)) ::
 (_get_cell, Gfun(Internal f_get_cell)) ::
 (_set_cell, Gfun(Internal f_set_cell)) ::
 (_init_grid, Gfun(Internal f_init_grid)) ::
 (_neighbors, Gfun(Internal f_neighbors)) ::
 (_world_step, Gfun(Internal f_world_step)) ::
 (_print_grid, Gfun(Internal f_print_grid)) ::
 (_main, Gfun(Internal f_main)) :: nil).

Definition public_idents : list ident :=
(_main :: _print_grid :: _world_step :: _neighbors :: _init_grid ::
 _set_cell :: _get_cell :: _putchar :: _printf :: ___builtin_debug ::
 ___builtin_fmin :: ___builtin_fmax :: ___builtin_fnmsub ::
 ___builtin_fnmadd :: ___builtin_fmsub :: ___builtin_fmadd ::
 ___builtin_clsll :: ___builtin_clsl :: ___builtin_cls ::
 ___builtin_expect :: ___builtin_unreachable :: ___builtin_va_end ::
 ___builtin_va_copy :: ___builtin_va_arg :: ___builtin_va_start ::
 ___builtin_membar :: ___builtin_annot_intval :: ___builtin_annot ::
 ___builtin_sel :: ___builtin_memcpy_aligned :: ___builtin_sqrt ::
 ___builtin_fsqrt :: ___builtin_fabsf :: ___builtin_fabs ::
 ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz :: ___builtin_clzll ::
 ___builtin_clzl :: ___builtin_clz :: ___builtin_bswap16 ::
 ___builtin_bswap32 :: ___builtin_bswap :: ___builtin_bswap64 ::
 ___compcert_i64_umulh :: ___compcert_i64_smulh :: ___compcert_i64_sar ::
 ___compcert_i64_shr :: ___compcert_i64_shl :: ___compcert_i64_umod ::
 ___compcert_i64_smod :: ___compcert_i64_udiv :: ___compcert_i64_sdiv ::
 ___compcert_i64_utof :: ___compcert_i64_stof :: ___compcert_i64_utod ::
 ___compcert_i64_stod :: ___compcert_i64_dtou :: ___compcert_i64_dtos ::
 ___compcert_va_composite :: ___compcert_va_float64 ::
 ___compcert_va_int64 :: ___compcert_va_int32 :: nil).

Definition prog : Clight.program := 
  mkprogram composites global_definitions public_idents _main Logic.I.


