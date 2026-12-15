/- Reading edition
Combines group, reduction and rationality inputs with bounded fiber witnesses to prove a
variant bounded index statement by extracting constants from each input.
-/

import P.PureShimura.A.AdelicDenominatorBoundsForMatrices
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GaloisTorusReductionAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction16
open Matrix Datum2
open Transfer4 (logT Eqv queryKey Lower2)
variable {p n m N N' M : ℕ} {a b : SquareMatrix n (HasBoundedProjectiveCoords p)} {q : PrimesAwayFromP p} {r : ℝ}
variable {g u x y : U n p}
theorem bounded_index_variant_of_inputs (grp : GroupStructureAndHeckeTori) (red : IsogenyRelationAxioms) (rat : ExpansionTermSymmetries) (output : boundedFiberWitnesses) : TorsionCommutingSubmonoidBound := fun D C g hD => by
  obtain ⟨c1, -, grp⟩ := grp D C g hD
  obtain ⟨c2, -, red⟩ := red D C g hD
  obtain ⟨ratConst, -, rat⟩ := rat D C g hD
  refine ⟨c1 + c2 + ratConst + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J hIndexJ using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have hMulRel := fun η η' => (r1 _ _ (hIndexJ η)).1 _ _ (hIndexJ η')
  have hMem := fun η : S => (r1 _ _ (hIndexJ η)).2 (h η η.2).2.2.1
  have hJMul : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (hIndexJ _)).1 _ _ (hMulRel η η').1).2.1 rfl
  let φ : S →* SquareMatrix e.s.N e.K := ⟨⟨J, by
    have := (inv_mem_and_mul_inv e.hH.1 (hMem 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← hJMul, one_mul]⟩, hJMul⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, boundedOne_iff_forall_prime.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (congruentMod_iff_entry_bounds.1 b q).entry_bound_one_of_close (norm_natCast_le_one5 q 3) one_entries_norm_le_one⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => FiniteGrowthAlgebra.G_entries_mem (e.eq_zero_of_zsmul_eq_zero (by omega)) (hMem η).1
  obtain ⟨f, hf⟩ := e.weightLevelSet e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := eq_one_of_pow_eq_one_near_one output e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (hMem _).2.1 (hMem _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((hMulRel _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
end PureShimura2.LatticeModel.Reduction16
