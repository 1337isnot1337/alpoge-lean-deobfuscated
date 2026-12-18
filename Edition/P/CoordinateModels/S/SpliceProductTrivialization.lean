/- Reading edition
Use cocycles and line cancellation to prove IsTrivialOn ⊥ for products of m + 1
additivity defects with nonzero pair sums. If χ − χ′ lies in defectIdeal ^ (m +
1), the chainOrbitPoint families at basis vector 1 satisfy UniformGeometricApprox.
-/

module

public import P.CoordinateModels.C.CoefficientChainsAndProjectiveNumerators
import P.CoordinateModels.S.SubmodulesModPowerPrime

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ) {ι : Type}

section ChainModule

private def shiftedIndex (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def spanLines (p m : ℕ) (s : Finset ℕ) : Condition p m := ⨆ l ∈ s, cyclicSubmodule (PrimeCoordinates.basisImage 1 l) (m + 3 - l)

private def chainModule (p m : ℕ) : Condition p m := spanLines p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem spanLines_fg (s : Finset ℕ) : (spanLines p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem smul_single_supported {s : Set ℕ} {l : ℕ} (h : l ∈ s) (c : ZMod (p ^ (m + 1))) :
    c • (basisVector l : LevelVector p m) ∈ Finsupp.supported (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) s :=
  Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ h)

omit [Fact p.Prime] in
private theorem spanLines_le_supported (s : Finset ℕ) : spanLines p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2 (smul_single_supported (Finset.mem_coe.2 hl) _)

omit [Fact p.Prime] in
private theorem spanLines_le_hyp {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : spanLines p m s ≤ hyp 1 a := fun _ hWitness =>
  mem_hyp_one_iff.2 ((Finsupp.mem_supported' _ _).1 (spanLines_le_supported s hWitness) a h)

omit [Fact p.Prime] in
private theorem chainModule_le_hyp : chainModule p m ≤ hyp 1 0 := spanLines_le_hyp (by simp)

omit [Fact p.Prime] in
private theorem spanLines_erase {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    spanLines p m s = cyclicSubmodule (basisVector a) (m + 3 - a) ⊔ spanLines p m (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Finset.iSup_insert _ _ _

omit [Fact p.Prime] in
private theorem linePoint_eq_span {i : ℕ} (hi : i ≤ m + 1) (a : LevelVector p m) : cyclicSubmodule a (m + 3 - (i + 2)) = spanSingleton (p ^ i • a) := by
  rw [cyclicSubmodule, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem pairModule_zero (i a b : ℕ) : (twistedBlock i a b 0 : Condition p m) = spanSingleton (p ^ i • basisVector a) ⊔ spanSingleton (p ^ (i + 1) • basisVector b) := by
  rw [twistedBlock, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem pairModule_le_supported (i a b : ℕ) : (twistedBlock i a b 0 : Condition p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [pairModule_zero, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (smul_single_supported (by simp) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (smul_single_supported (by simp) _))

omit [Fact p.Prime] in
private theorem chainModule_split {i : ℕ} (hi : i ≤ m) : chainModule p m = twistedBlock i (shiftedIndex m i) (shiftedIndex m (i + 1)) 0 ⊔
    spanLines p m (((Finset.Ico 2 (m + 3)).erase (shiftedIndex m i)).erase (shiftedIndex m (i + 1))) := by
  rw [chainModule, spanLines_erase (a := i + 2) (by simp; omega), linePoint_eq_span (by omega), pairModule_zero, shiftedIndex, ite_eq_left hi, sup_assoc]
  congr 1
  rcases hi.lt_or_eq with hi | rfl
  · rw [shiftedIndex, ite_eq_left (by omega), spanLines_erase (a := i + 1 + 2) (by simp; omega), linePoint_eq_span (by omega)]
  · rw [shiftedIndex, ite_eq_right (by omega), Finset.erase_eq_of_notMem (a := 1) (by simp),
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (i + 1))), ZMod.natCast_self, zero_smul, spanSingleton, Submodule.span_zero_singleton,
      bot_sup_eq]

omit [Fact p.Prime] in
private theorem disjoint_span_of_coord {v : LevelVector p m} (hWitness : v 0 = 1) {N : Condition p m} (hN : N ≤ hyp 1 0) : Disjoint (spanSingleton v) N := by
  refine Submodule.disjoint_def.2 fun w hw hw' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have : c = 0 := by simpa [hWitness] using mem_hyp_one_iff.1 (hN hw')
  rw [this, zero_smul]

omit [Fact p.Prime] in
private theorem span_add_mem_sup {v w : LevelVector p m} {N : Condition p m} (hw : w ∈ N) : spanSingleton (v + w) ⊔ N = spanSingleton v ⊔ N := by
  have key : ∀ {v w : LevelVector p m}, w ∈ N → spanSingleton (v + w) ⊔ N ≤ spanSingleton v ⊔ N := fun hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hw)) le_sup_right
  refine le_antisymm (key hw) ?_
  simpa using key (v := v + w) (N.neg_mem hw)

private theorem lift_apply_ne {a b : ℕ} (h : a ≠ b) (χ : MulGroupRing (ι → PrimeFieldClosure p)) (t : ι → PrimeFieldClosure p) :
    scaleChain χ (basisVector b : LevelVector p m) t a = 0 := by
  simp [scaleChain, Finsupp.single_eq_of_ne h]

end ChainModule

namespace EquivariantGaussianEmbedding
def IsTrivialOn (N : Condition p m) (x : CoeffChains p m ι) : Prop :=
  UniformGeometricApprox p (fun D i => X.chainOrbitPoint x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (spanSingleton (basisVector 0)) ⊞₂ X.ζ N
variable {X} {N : Condition p m} {x y : CoeffChains p m ι}
theorem IsTrivialOn.zero_chain : X.IsTrivialOn N (0 : CoeffChains p m ι) := UniformGeometricApprox.of_eq2 fun D i => by rw [chainOrbitPoint_zero]

private theorem IsTrivialOn.shift (h : isTame N) (hN : N ≤ hyp 1 0) (hx : X.IsTrivialOn N x) (y : CoeffChains p m ι) :
    UniformGeometricApprox p (fun D i => X.chainOrbitPoint (y + x) D i ⊞₂ X.ζ N) fun D i => X.chainOrbitPoint y D i ⊞₂ X.ζ N := by
  have e : ∀ z : CoeffChains p m ι, UniformGeometricApprox p (fun D i => X.chainAction y D i • (X.chainOrbitPoint z D i ⊞₂ X.ζ N))
      fun D i => X.chainOrbitPoint (y + z) D i ⊞₂ X.ζ N := fun z =>
    (UniformGeometricApprox.of_eq2 fun D i => by rw [ValPreservingAut.smul_box, X.chainAction_smul_of_le_hyp y D i h hN]).trans ((X.stable_chainAction_add y z).box (.refl2 _))
  have e₀ := e 0
  rw [add_zero] at e₀
  exact (e x).symm.trans ((UniformGeometricApprox.smul _ (UniformGeometricApprox.trans hx IsTrivialOn.zero_chain.symm)).trans e₀)

theorem IsTrivialOn.add (h : isTame N) (hN : N ≤ hyp 1 0) (hx : X.IsTrivialOn N x) (hy : X.IsTrivialOn N y) : X.IsTrivialOn N (x + y) :=
  (hy.shift h hN x).trans hx

theorem IsTrivialOn.neg2 (h : isTame N) (hN : N ≤ hyp 1 0) (hx : X.IsTrivialOn N x) : X.IsTrivialOn N (-x) := by
  have e := hx.shift h hN (-x)
  rw [neg_add_cancel] at e
  exact e.symm.trans IsTrivialOn.zero_chain

variable (X)

private theorem trivial_one_first : X.IsTrivialOn (chainModule p m) (scaleChain (1 : MulGroupRing (ι → PrimeFieldClosure p)) (basisVector (shiftedIndex m 0))) := by
  have one : scaleChain (1 : MulGroupRing (ι → PrimeFieldClosure p)) (basisVector (shiftedIndex m 0) : LevelVector p m) = Finsupp.single 1 (basisVector 2) := by
    simpa [monoElt, shiftedIndex, MonoidAlgebra.one_def] using scaleChain_single (p := p) (m := m) (ι := ι) 1 1 (basisVector 2)
  have mem : (basisVector 2 : LevelVector p m) ∈ chainModule p m := by
    rw [chainModule, spanLines_erase (a := 0 + 2) (by simp), linePoint_eq_span (by omega), pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have sum : ∀ v : LevelVector p m, v 0 = 1 → X.ζ (spanSingleton v) ⊞₂ X.ζ (chainModule p m) = X.ζ (spanSingleton v ⊔ chainModule p m) := fun _ hWitness =>
    (X.zeta_sup_disjoint (.inl (Submodule.fg_span_singleton _)) (.inl (spanLines_fg _)) (disjoint_span_of_coord hWitness chainModule_le_hyp)).symm
  rw [IsTrivialOn, one]
  refine ((X.stable_chainOrbitPoint_single _).box (.refl2 _)).trans (.of_eq2 fun _ _ => ?_)
  change X.ζ (spanSingleton (basisVector 0 + (basisVector 2).erase 0)) ⊞₂ _ = _
  rw [Finsupp.erase_single_ne (by omega), sum _ (by simp), sum _ (by simp), span_add_mem_sup mem]

section Step
variable {a b : ℕ} (s t : ι → PrimeFieldClosure p)

variable (a b) in
private def spliceCocycle (D : ℕ) (x : ι) : ValPreservingAut (Ω.Sub Unit) :=
  (X.torusConjugate a (basisVector b) D (t x))⁻¹ * X.torusConjugate a (basisVector b) D (s x + t x) * (X.torusConjugate a (basisVector b) D (s x))⁻¹

private theorem spliceCocycle_fix (D : ℕ) (x : ι) (h : isTame N) (hN : N ≤ hyp 1 a) : X.spliceCocycle a b s t D x • X.ζ N = X.ζ N := by
  have inv : ∀ r, (X.torusConjugate a (basisVector b) D r)⁻¹ • X.ζ N = X.ζ N := fun r => inv_smul_eq_iff.2 (X.torusConjugate_smul_of_le_hyp _ _ _ _ h hN).symm
  rw [spliceCocycle, mul_smul, mul_smul, inv, X.torusConjugate_smul_of_le_hyp _ _ _ _ h hN, inv]

private theorem spliceCocycle_conj (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : MulGroupRing (ι → PrimeFieldClosure p)) :
    UniformGeometricApprox p (fun D x => X.spliceCocycle a b s t D x • X.chainOrbitPoint (scaleChain χ (basisVector a)) D x)
      (X.chainOrbitPoint (scaleChain χ (basisVector a) + -scaleChain (χ * additivityDefect s t) (basisVector b))) := by
  have off : ∀ (χ' : MulGroupRing (ι → PrimeFieldClosure p)) {y : CoeffChains p m ι}, (∀ r, y r a = 0) → ∀ r, (scaleChain χ' (basisVector b) + y : CoeffChains p m ι) r a = 0 :=
    fun χ' y hy r => by rw [Finsupp.add_apply, Finsupp.add_apply, lift_apply_ne hab, hy, add_zero]
  have h₀ : ∀ r, (0 : CoeffChains p m ι) r a = 0 := fun _ => rfl
  have h₁ := X.stable_torusConjugate_inv_shift ha χ h₀ hb hab s
  have h₂ := X.stable_torusConjugate_shift ha χ (off (-(monoElt s * χ)) h₀) hb hab (s + t)
  have h₃ := X.stable_torusConjugate_inv_shift ha χ (off (monoElt (s + t) * χ) (off (-(monoElt s * χ)) h₀)) hb hab t
  have e : scaleChain (-(monoElt t * χ)) (basisVector b) + (scaleChain (monoElt (s + t) * χ) (basisVector b) + (scaleChain (-(monoElt s * χ)) (basisVector b) + 0)) =
      -scaleChain (χ * additivityDefect s t) (basisVector b : LevelVector p m) := by
    rw [add_zero, ← scaleChain_add, ← scaleChain_add, ← scaleChain_neg, additivityDefect]
    congr 1
    ring
  rw [e] at h₃
  rw [add_zero (scaleChain χ (basisVector a))] at h₁
  exact (UniformGeometricApprox.of_eq2 fun D x => by rw [spliceCocycle, mul_smul, mul_smul]; rfl).trans
    ((UniformGeometricApprox.smul _ ((UniformGeometricApprox.smul _ h₁).trans h₂)).trans h₃)

private theorem trivial_mul_splice (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : isTame N) (hN : N ≤ hyp 1 0)
    (rel : UniformGeometricApprox p (fun D x => X.spliceCocycle a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : MulGroupRing (ι → PrimeFieldClosure p)}
    (hχ : X.IsTrivialOn N (scaleChain χ (basisVector a))) : X.IsTrivialOn N (scaleChain (χ * additivityDefect s t) (basisVector b)) := by
  have hBasisZeroLeHyp : spanSingleton (basisVector 0 : LevelVector p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff.2 (Finsupp.single_eq_of_ne ha))
  have hScaleChainDiff : X.IsTrivialOn N (scaleChain χ (basisVector a) + -scaleChain (χ * additivityDefect s t) (basisVector b)) := by
    refine ((X.spliceCocycle_conj s t ha hb hab χ).symm.box rel.symm).trans ?_
    refine (UniformGeometricApprox.of_eq2 fun D x => (ValPreservingAut.smul_box _ _ _).symm).trans ((UniformGeometricApprox.smul _ hχ).trans ?_)
    refine (UniformGeometricApprox.of_eq2 fun D x => ?_).trans ((UniformGeometricApprox.refl2 _).box rel)
    rw [ValPreservingAut.smul_box, X.spliceCocycle_fix s t D x (.inl (Submodule.fg_span_singleton _)) hBasisZeroLeHyp]
  simpa using hχ.add h hN (hScaleChainDiff.neg2 h hN)

private theorem spliceCocycle_chain_fix {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    UniformGeometricApprox p (fun D x => X.spliceCocycle (shiftedIndex m i) (shiftedIndex m (i + 1)) s t D x • X.ζ (chainModule p m)) fun _ _ => X.ζ (chainModule p m) := by
  have ne : shiftedIndex m i ≠ shiftedIndex m (i + 1) := by unfold shiftedIndex; split_ifs <;> omega
  have fg : (twistedBlock i (shiftedIndex m i) (shiftedIndex m (i + 1)) 0 : Condition p m).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  rw [chainModule_split hi, X.zeta_sup_disjoint (.inl fg) (.inl (spanLines_fg _)) ((Finsupp.disjoint_supported_supported (by
    simp +contextual [Set.disjoint_left])).mono (pairModule_le_supported _ _ _) (spanLines_le_supported _))]
  refine (UniformGeometricApprox.of_eq2 fun D x => ?_).trans ((X.stable_cocycle hi ne s t hst).box (.refl2 _))
  rw [ValPreservingAut.smul_box, X.spliceCocycle_fix s t D x (.inl (spanLines_fg _)) (spanLines_le_hyp (by simp)), spliceCocycle]

end Step

private theorem trivial_chain_prod (s t : ℕ → ι → PrimeFieldClosure p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ} (hi : i ≤ m + 1) :
    X.IsTrivialOn (chainModule p m) (scaleChain (∏ j ∈ Finset.range i, additivityDefect (s j) (t j)) (basisVector (shiftedIndex m i))) := by
  induction i with
  | zero => exact X.trivial_one_first
  | succ i ih =>
    rw [Finset.prod_range_succ]
    refine X.trivial_mul_splice _ _ ?_ ?_ ?_ (.inl (spanLines_fg _)) chainModule_le_hyp (X.spliceCocycle_chain_fix _ _ (by omega) (h i)) (ih (by omega))
    all_goals unfold shiftedIndex; split_ifs <;> omega

private theorem trivial_bot_of_chain {χ : MulGroupRing (ι → PrimeFieldClosure p)} (h : X.IsTrivialOn (chainModule p m) (scaleChain χ (basisVector 1))) : X.IsTrivialOn ⊥ (scaleChain χ (basisVector 1)) := by
  have line : ∀ l, l ≠ 0 → ∀ u ∈ hyp (1 : LinearGroup p m) l, compatibleAt 1 l (spanSingleton (basisVector 0 + u.erase 0)) := fun l hl u hu =>
    .inl ⟨Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff.2 (by
      simp [Finsupp.single_eq_of_ne hl, Finsupp.erase_ne hl, mem_hyp_one_iff.1 hu]))⟩
  refine UniformGeometricApprox.box ?_ (.refl2 _)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun D hD x => controlled_approx_cancel_finset_lines 1 (Finset.Ico 2 (m + 3)) (j := fun l => m + 3 - l) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) (hD x)⟩
  all_goals have hl₂ : 2 ≤ l := (Finset.mem_Ico.1 hl).1
  · omega
  · exact X.chainOrbitPoint_over (line l (by omega)) (.inr ⟨cofinite_hyp 1 0, mem_hyp_one_iff.2 (Finsupp.single_eq_of_ne (by omega))⟩)
      (fun r => mem_hyp_one_iff.2 (lift_apply_ne (by omega) χ r)) D x
  · exact .zeta (by simpa using line l (by omega) 0 (zero_mem _))

theorem trivial_bot_prod (s t : Fin (m + 1) → ι → PrimeFieldClosure p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.IsTrivialOn ⊥ (scaleChain (∏ j, additivityDefect (s j) (t j)) (basisVector 1)) := by
  have e := X.trivial_chain_prod (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ => h _) le_rfl
  rw [Finset.prod_range, shiftedIndex, ite_eq_right (by omega)] at e
  simp only [Fin.ofNat_val_eq_self] at e
  exact X.trivial_bot_of_chain e

theorem approx_chainOrbitPoint_of_sub_mem_pow {χ χ' : MulGroupRing (ι → PrimeFieldClosure p)} (h : χ - χ' ∈ defectIdeal (ι → PrimeFieldClosure p) ^ (m + 1)) :
    UniformGeometricApprox p (X.chainOrbitPoint (scaleChain χ (basisVector 1))) (X.chainOrbitPoint (scaleChain χ' (basisVector 1))) := by
  have adm : isTame (⊥ : Condition p m) := .inl Submodule.fg_bot
  have fx : X.IsTrivialOn ⊥ (scaleChain (χ - χ') (basisVector 1)) := by
    refine AddSubgroup.closure_induction (p := fun ψ _ => X.IsTrivialOn ⊥ (scaleChain ψ (basisVector 1))) ?_ ?_ ?_ ?_ (pow_mem_closure_products m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact X.trivial_bot_prod s t hst
    · rw [scaleChain_zero]; exact IsTrivialOn.zero_chain
    · intro ψ ψ' _ _ hψ hψ'
      rw [scaleChain_add]; exact hψ.add adm bot_le hψ'
    · intro ψ _ hψ
      rw [scaleChain_neg]; exact hψ.neg2 adm bot_le
  have e := fx.shift adm bot_le (scaleChain χ' (basisVector 1))
  rw [← scaleChain_add, add_sub_cancel, X.isGaussianEmbedding.bot] at e
  simpa only [box_zero] using e
end EquivariantGaussianEmbedding

end AuxiliaryTheory.CoordinateModels
