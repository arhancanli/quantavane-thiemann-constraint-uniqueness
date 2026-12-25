import TUStatements
/-! Prints the definitions used in the main statements, the main statements, and the axioms used by every theorem. -/
#print TU.defect
#print TU.boundaryForm
#print TU.Blocks
#print TU.Blocks.formal
#print TU.finSums
#print TU.Blocks.reach
#print TU.Blocks.flux
#print TU.CutOff
#print TU.v
#print TU.Del
#print TU.w
#print TU.p
#print TU.u₁
#print TU.u₂
#print TU.e₁
#print TU.e₂
#print TU.sp
#print TU.sm
#print TU.beta
#print TU.d
#print TU.o
#print TU.c
#print TU.IsEigenvector
#check @TUStatements.defect_iff
#check @TUStatements.flux_criterion
#check @TUStatements.definite_form_pos
#check @TUStatements.definite_form_neg
#check @TUStatements.definite_form_rank
#check @TUStatements.blocks_flux_criterion
#check @TUStatements.blocks_infinite_indices
#check @TUStatements.d_bounds
#check @TUStatements.c_formula
#check @TUStatements.c_bounds
#check @TUStatements.C31_eigenvalue
#check @TUStatements.C_simple
#check @TUStatements.C30_C32_gap
#print axioms TU.mem_defect
#print axioms TU.mem_rangeShift
#print axioms TU.exists_of_mem_rangeShift
#print axioms TU.defect_eq
#print axioms TU.isClosed_defect
#print axioms TU.four_im_le
#print axioms TU.inner_adjoint
#print axioms TU.mem_defect_iff
#print axioms TU.boundaryForm_self
#print axioms TU.neg_I_mul_boundaryForm_self
#print axioms TU.boundaryForm_add_right
#print axioms TU.boundaryForm_smul_right
#print axioms TU.boundaryForm_zero_right
#print axioms TU.boundaryForm_conj
#print axioms TU.boundaryForm_sum_right
#print axioms TU.boundaryForm_sum_left
#print axioms TU.im_inner_sub
#print axioms TU.flux_le
#print axioms TU.conj_real_mul_I
#print axioms TU.flux_nonpos
#print axioms TU.shiftMap_apply
#print axioms TU.exists_injective
#print axioms TU.rank_le_defect
#print axioms TU.defect_infinite
#print axioms TU.adjoint_topologicalClosure
#print axioms TU.isClosable
#print axioms TU.closure_adjoint
#print axioms TU.closure_not_selfAdjoint
#print axioms TU.defect_infinite_of_diagonal
#print axioms TU.Blocks.far'
#print axioms TU.Blocks.formal_add
#print axioms TU.Blocks.formal_smul
#print axioms TU.Blocks.formal_eq_sum
#print axioms TU.Blocks.formal_zero_of_notMem
#print axioms TU.Blocks.formal_symm
#print axioms TU.exists_support
#print axioms TU.memℓp_of_finset
#print axioms TU.Blocks.memℓp_formal
#print axioms TU.Blocks.op_apply
#print axioms TU.inner_eq_sum
#print axioms TU.Blocks.inner_op
#print axioms TU.Blocks.symmetric
#print axioms TU.dense_finSums
#print axioms TU.Blocks.dense_domain
#print axioms TU.Blocks.mem_adjoint
#print axioms TU.Blocks.adjoint_toAdj
#print axioms TU.Blocks.flux_eq
#print axioms TU.tendsto_cutoff
#print axioms TU.Blocks.tendsto_flux
#print axioms TU.Blocks.flux_criterion
#print axioms TU.Blocks.flux_infinite
#print axioms TU.exchange_mem
#print axioms TU.exchange_infinite
#print axioms TU.quarter_pow
#print axioms TU.v_nonneg
#print axioms TU.v_pow
#print axioms TU.w_pos
#print axioms TU.w_pow
#print axioms TU.v_succ_pow
#print axioms TU.v_succ_pos
#print axioms TU.v_lt
#print axioms TU.Del_pos
#print axioms TU.Del_mul
#print axioms TU.one_le_Del
#print axioms TU.Del_le_one
#print axioms TU.t_pos
#print axioms TU.t_pow
#print axioms TU.t_cube
#print axioms TU.d_eq
#print axioms TU.d_pos
#print axioms TU.sqrt_succ
#print axioms TU.rpow_neg_seven
#print axioms TU.d_lower
#print axioms TU.d_upper
#print axioms TU.beta_eq
#print axioms TU.sqrt_w
#print axioms TU.c_nonneg
#print axioms TU.c_sq
#print axioms TU.cast_succ'
#print axioms TU.Del_succ
#print axioms TU.pow_small
#print axioms TU.small
#print axioms TU.a_lower
#print axioms TU.a_upper
#print axioms TU.b_lower
#print axioms TU.b_upper
#print axioms TU.R_exists
#print axioms TU.R_upper
#print axioms TU.R_lower
#print axioms TU.r_upper
#print axioms TU.r_lower
#print axioms TU.e1_bounds
#print axioms TU.e2_bounds
#print axioms TU.ff_eq
#print axioms TU.X_bounds
#print axioms TU.Y_bounds
#print axioms TU.XY_bounds
#print axioms TU.ff_upper
#print axioms TU.ff_lower
#print axioms TU.gam_scale
#print axioms TU.c_alg
#print axioms TU.scaled_exists
#print axioms TU.y_small
#print axioms TU.numerator_le
#print axioms TU.c_tail
#print axioms TU.tendsto_of_close
#print axioms TU.limit_alg
#print axioms TU.c_tendsto
#print axioms TU.pol_zero
#print axioms TU.pol_one
#print axioms TU.pol_add_two
#print axioms TU.eigenvector_eq
#print axioms TU.eigenvalue_iff
#print axioms TU.tr_top
#print axioms TU.tr_eq
#print axioms TU.tr_mem
#print axioms TU.tr_den
#print axioms TU.tr_mul
#print axioms TU.tr_continuousOn
#print axioms TU.isCompact_box
#print axioms TU.box_ge
#print axioms TU.exists_of_truncated
#print axioms TU.trunc_ge
#print axioms TU.trunc_zero
#print axioms TU.trunc_box
#print axioms TU.trunc_mul
#print axioms TU.weyl_of_box
#print axioms TU.weyl_exists
#print axioms TU.weyl_root
#print axioms TU.lower_le
#print axioms TU.upper_le
#print axioms TU.weyl_pos
#print axioms TU.weyl_tail
#print axioms TU.dfc_step
#print axioms TU.bd_eq
#print axioms TU.bd_of_summable
#print axioms TU.summable_of_bd
#print axioms TU.weyl_mono
#print axioms TU.bd_strict
#print axioms TU.unique_eigenvalue
#print axioms TU.no_eigenvalue_low
#print axioms TU.no_eigenvalue_high
#print axioms TU.S_pos_nat
#print axioms TU.S_pos
#print axioms TU.div_lb
#print axioms TU.div_ub
#print axioms TU.cast_sub_ge
#print axioms TU.mem_nonneg
#print axioms TU.mem_add
#print axioms TU.mem_natI
#print axioms TU.mem_ratI
#print axioms TU.mem_mul
#print axioms TU.mem_abs
#print axioms TU.mem_sub
#print axioms TU.okQ_mem
#print axioms TU.root_mem
#print axioms TU.okV
#print axioms TU.okW
#print axioms TU.v_mem
#print axioms TU.w_mem
#print axioms TU.v_le_w
#print axioms TU.factor₁
#print axioms TU.factor₂
#print axioms TU.gamI_mem
#print axioms TU.gam_mem
#print axioms TU.denI_mem
#print axioms TU.den_mem
#print axioms TU.okB
#print axioms TU.c_sq_quot
#print axioms TU.denR_pos
#print axioms TU.c_sq_mem
#print axioms TU.u31_ok
#print axioms TU.l31_ok
#print axioms TU.v31_ok
#print axioms TU.u30_ok
#print axioms TU.u32_ok
#print axioms TU.l32_ok
#print axioms TU.u31_end
#print axioms TU.v31_end
#print axioms TU.u30_end
#print axioms TU.u32_end
#print axioms TU.l31_end
#print axioms TU.l32_end
#print axioms TU.l31_bd
#print axioms TU.v31_bd
#print axioms TU.u30_bd
#print axioms TU.l32_bd
#print axioms TU.seq_le
#print axioms TU.seq_gt
#print axioms TU.seq_two
#print axioms TU.seq_last
#print axioms TU.seq_nonneg
#print axioms TU.seq_end
#print axioms TU.c_pos
#print axioms TU.lift_up
#print axioms TU.lift_lo
#print axioms TU.upOK_step
#print axioms TU.loOK_step
#print axioms TU.upper_of_list
#print axioms TU.a31_real
#print axioms TU.b31_real
#print axioms TU.a30_real
#print axioms TU.b30_real
#print axioms TU.sq_lt_c0
#print axioms TU.bd_scale₁
#print axioms TU.bd_scale₂
#print axioms TU.bd_lower
#print axioms TU.bd_upper
#print axioms TU.bd31_lower
#print axioms TU.bd31_upper
#print axioms TU.seq_zero
#print axioms TU.C31
#print axioms TU.C30
#print axioms TU.C32
#print axioms TUStatements.defect_iff
#print axioms TUStatements.flux_criterion
#print axioms TUStatements.definite_form_pos
#print axioms TUStatements.definite_form_neg
#print axioms TUStatements.definite_form_rank
#print axioms TUStatements.blocks_flux_criterion
#print axioms TUStatements.blocks_infinite_indices
#print axioms TUStatements.d_bounds
#print axioms TUStatements.c_formula
#print axioms TUStatements.c_bounds
#print axioms TUStatements.C31_eigenvalue
#print axioms TUStatements.C_simple
#print axioms TUStatements.C30_C32_gap
