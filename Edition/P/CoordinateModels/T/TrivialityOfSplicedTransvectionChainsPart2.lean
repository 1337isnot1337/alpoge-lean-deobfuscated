/- Reading edition
Defines when a coefficient chain asymptotically acts trivially modulo a block, shows
closure under addition and negation, and uses commutator splicing of conjugated
transvections to trivialize products of m+1 symbols.
-/

module

public import P.CoordinateModels.C.CoefficientChainsAndTorusOrbitsPart2
import P.CoordinateModels.L.LowBlocksTamenessAndLogIndicesPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

section EncodesPermutation

private def shiftedIndex (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def spanLines (p m : ℕ) (s : Finset ℕ) : Condition p m := ⨆ l ∈ s, linearCombo (PrimeCoordinates.survives 1 l) (m + 3 - l)

private def chainModule (p m : ℕ) : Condition p m := spanLines p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem spanLines_fg (s : Finset ℕ) : (spanLines p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem spanLines_le_supported (s : Finset ℕ) :
    spanLines p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ hl))

omit [Fact p.Prime] in
private theorem spanLines_le_hyp {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : spanLines p m s ≤ hyp 1 a :=
  (spanLines_le_supported s).trans fun _ hWitness => mem_hyp_one_iff.2 ((Finsupp.mem_supported' _ _).1 hWitness a h)

omit [Fact p.Prime] in
private theorem spanLines_erase {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    spanLines p m s = linearCombo (basisVector a) (m + 3 - a) ⊔ spanLines p m (s.erase a) := by
  unfold spanLines
  conv_lhs => rw [← Finset.insert_erase h]
  rw [Finset.iSup_insert]
  rfl

omit [Fact p.Prime] in
private theorem linePoint_eq_span {i : ℕ} (hi : i ≤ m + 1) (a : LevelVector p m) :
    linearCombo a (m + 3 - (i + 2)) = toFamily2 (p ^ i • a) := by
  rw [linearCombo, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem pairModule_le_supported (i a b : ℕ) :
    (twistedBlock i a b 0 : Condition p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [twistedBlock, _root_.zero_smul, add_zero]
  refine sup_le ?_ ?_ <;>
    exact (Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (Finsupp.single_mem_supported _ _ (by simp)) _)

omit [Fact p.Prime] in
private theorem chainModule_split {i : ℕ} (hi : i ≤ m) : chainModule p m = twistedBlock i (shiftedIndex m i) (shiftedIndex m (i + 1)) 0 ⊔
    spanLines p m (((Finset.Ico 2 (m + 3)).erase (shiftedIndex m i)).erase (shiftedIndex m (i + 1))) := by
  have h0 : shiftedIndex m i = i + 2 := by unfold shiftedIndex; split <;> omega
  rw [chainModule, h0, spanLines_erase (a := i + 2) (Finset.mem_Ico.2 ⟨by omega, by omega⟩),
    linePoint_eq_span (i := i) (by omega), twistedBlock, _root_.zero_smul,
    add_zero, sup_assoc]
  congr 1
  rcases Nat.lt_or_ge i m with h | h
  · have h1 : shiftedIndex m (i + 1) = i + 3 := by unfold shiftedIndex; split <;> omega
    rw [h1,
      spanLines_erase (a := i + 3) (Finset.mem_erase.2 ⟨by omega, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩),
      linePoint_eq_span (i := i + 1) (by omega)]
  · have h1 : shiftedIndex m (i + 1) = 1 := by unfold shiftedIndex; split <;> omega
    have e1 : (p ^ (i + 1) • basisVector 1 : LevelVector p m) = 0 := by
      rw [show i + 1 = m + 1 by omega,     ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))),
        ZMod.natCast_self, _root_.zero_smul]
    have hs : ((Finset.Ico 2 (m + 3)).erase (i + 2)).erase 1 =
        (Finset.Ico 2 (m + 3)).erase (i    + 2) :=
      Finset.erase_eq_self.2 (by simp)
    rw [h1, e1, show toFamily2 (0 : LevelVector p m) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl, bot_sup_eq,
      hs]

omit [Fact p.Prime] in
private theorem span_le_hyp_of_coord_eq_zero {v : LevelVector p m} {c : ℕ} (h : v c = 0) : toFamily2 v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff.2 h)

omit [Fact p.Prime] in
private theorem disjoint_span_of_coord {v : LevelVector p m} (hWitness : v 0 = 1) {N : Condition p m} (hN : N ≤ hyp 1 0) :
    Disjoint (toFamily2 v) N := by
  rw [Submodule.disjoint_def]
  intro w hw hw'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c = 0 := by simpa [hWitness] using mem_hyp_one_iff.1 (hN hw')
  rw [hc, _root_.zero_smul]

omit [Fact p.Prime] in
private theorem span_add_mem_sup {v w : LevelVector p m} {N : Condition p m} (hw : w ∈ N) :
    toFamily2 (v + w) ⊔ N = toFamily2 v ⊔ N := by
  have key : ∀ {v w : LevelVector p m}, w ∈ N → toFamily2 (v + w) ⊔ N ≤ toFamily2 v ⊔ N := fun {v w} hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self v) hw)) le_sup_right
  have k' := key (v := v + w) (neg_mem hw)
  rw [add_neg_cancel_right] at k'
  exact le_antisymm (key hw) k'

end EncodesPermutation

namespace TorusOrbits
def IsTrivialOn (N : Condition p m) (x : CoeffChains p m ι) : Prop :=
  UniformGeometricApprox p (fun D i => X.projectiveNumerator x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (toFamily2 (basisVector 0)) ⊞₂ X.ζ N
variable {X} {N : Condition p m} {x y : CoeffChains p m ι}
theorem IsTrivialOn.topPath : X.IsTrivialOn N (0 : CoeffChains p m ι) :=
  UniformGeometricApprox.of_eq2 fun D i => by rw [X.projectiveNumerator_zero]

private theorem IsTrivialOn.shift (h : isTame N) (hN : N ≤ hyp 1 0) (hx : X.IsTrivialOn N x) (y : CoeffChains p m ι) :
    UniformGeometricApprox p (fun D i => X.projectiveNumerator (y + x) D i ⊞₂ X.ζ N) fun D i => X.projectiveNumerator y D i ⊞₂ X.ζ N := by
  have L : ∀ z, UniformGeometricApprox p (fun D i => X.chainAction y D i • (X.projectiveNumerator z D i ⊞₂ X.ζ N))
      fun D i => X.projectiveNumerator (y + z) D i ⊞₂ X.ζ N := fun z =>
    (UniformGeometricApprox.of_eq2 fun D i => by rw [ValPreservingAut.smul_box, X.chainAction_smul_of_le_hyp y D i h hN]).trans
      ((X.stable_chainAction_add y z).box (UniformGeometricApprox.refl2 fun _ _ => X.ζ N))
  unfold IsTrivialOn at hx
  refine (L x).symm.trans ((hx.smul (X.chainAction y)).trans ?_)
  simpa only [add_zero, X.projectiveNumerator_zero] using L 0

theorem IsTrivialOn.add (h : isTame N) (hN : N ≤ hyp 1 0) (hx : X.IsTrivialOn N x) (hy : X.IsTrivialOn N y) :
    X.IsTrivialOn N (x + y) :=
  (IsTrivialOn.shift h hN hy x).trans hx

theorem IsTrivialOn.neg2 (h : isTame N) (hN : N ≤ hyp 1 0) (hx : X.IsTrivialOn N x) : X.IsTrivialOn N (-x) := by
  have S := IsTrivialOn.shift h hN hx (-x)
  rw [neg_add_cancel] at S
  exact S.symm.trans (UniformGeometricApprox.of_eq2 fun D i => by rw [X.projectiveNumerator_zero])

variable (X)

private theorem trivial_one_first : X.IsTrivialOn (chainModule p m) (scaleChain (1 : MulGroupRing (ι → PrimeFieldClosure p)) (basisVector (shiftedIndex m 0))) := by
  have h0 : shiftedIndex m 0 = 2 := by unfold shiftedIndex; split <;> omega
  have e : scaleChain (1 : MulGroupRing (ι → PrimeFieldClosure p)) (basisVector (shiftedIndex m 0) : LevelVector p m) = Finsupp.single 1 (basisVector 2) := by
    simpa [h0, monoElt_one] using scaleChain_single (p := p) (m := m) (1 : ℤ) (1 : ι → PrimeFieldClosure p) (basisVector 2)
  have mem : (basisVector 2 : LevelVector p m) ∈ chainModule p m := by
    rw [chainModule, spanLines_erase (a := 2) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), linePoint_eq_span (i := 0) (by omega),
      pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have z (v : LevelVector p m) (hWitness : v 0 = 1) : X.ζ (toFamily2 v ⊔ chainModule p m) = X.ζ (toFamily2 v) ⊞₂ X.ζ (chainModule p m) :=
    X.zeta_sup_disjoint (.inl (Submodule.fg_span_singleton _)) (.inl (spanLines_fg _))
      (disjoint_span_of_coord hWitness (spanLines_le_hyp (by simp)))
  unfold IsTrivialOn
  rw [e]
  refine ((X.stable_projectiveNumerator_single (basisVector 2)).box (UniformGeometricApprox.refl2 fun _ _ => X.ζ (chainModule p m))).trans (UniformGeometricApprox.of_eq2 fun D i => ?_)
  show X.ζ (toFamily2 (basisVector 0 + (basisVector 2 : LevelVector p m).erase 0)) ⊞₂ X.ζ (chainModule p m) = _
  rw [Finsupp.erase_single_ne (by decide : (0 : ℕ) ≠ 2),
    ← z _ (by simp), span_add_mem_sup mem, z _ (by simp)]

section Step
variable {a b : ℕ} (s t : ι → PrimeFieldClosure p)

variable (a b) in
private def spliceComm (D : ℕ) (x : ι) : ValPreservingAut (Ω.Sub Unit) :=
  (X.indicatorWeight a (basisVector b) D (t x))⁻¹ * X.indicatorWeight a (basisVector b) D (s x + t x) * (X.indicatorWeight a (basisVector b) D (s x))⁻¹

private theorem spliceComm_fix (D : ℕ) (x : ι) (h : isTame N) (hN : N ≤ hyp 1 a) :
    X.spliceComm a b s t D x • X.ζ N = X.ζ N := by
  have g := fun r => X.torusConjugate_smul_of_le_hyp a (basisVector b) D r h hN
  rw [spliceComm, mul_smul, mul_smul, inv_smul_eq_iff.2 (g (s x)).symm, g,
    inv_smul_eq_iff.2 (g (t x)).symm]

private theorem spliceComm_conj (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : MulGroupRing (ι → PrimeFieldClosure p)) :
    UniformGeometricApprox p (fun D x => X.spliceComm a b s t D x • X.projectiveNumerator (scaleChain χ (basisVector a)) D x)
      (X.projectiveNumerator (scaleChain χ (basisVector a) + -scaleChain (χ * additivityDefect s t) (basisVector b))) := by
  have h0 : ∀ u, (0 : CoeffChains p m ι) u a = 0 := fun _ => rfl
  have h1 := scaleChain_add_apply_eq_zero hab (-(monoElt s * χ)) h0
  have h2 := scaleChain_add_apply_eq_zero hab (monoElt (s + t) * χ) h1
  refine (UniformGeometricApprox.of_eq2 fun D x => ?_).trans
    ((((X.stable_torusConjugate_inv_shift ha χ h0 hb hab s).smul fun D x => X.indicatorWeight a (basisVector b) D (s x + t x)).smul
      fun D x => (X.indicatorWeight a (basisVector b) D (t x))⁻¹).trans
    (((X.stable_torusConjugate_shift ha χ h1 hb hab (s + t)).smul fun D x => (X.indicatorWeight a (basisVector b) D (t x))⁻¹).trans
      ((X.stable_torusConjugate_inv_shift ha χ h2 hb hab t).trans (UniformGeometricApprox.of_eq2 fun D x => congrArg (X.projectiveNumerator · D x)
        (by rw [add_zero, ← scaleChain_add, ← scaleChain_add, ← scaleChain_neg, additivityDefect]; congr 2; ring)))))
  rw [spliceComm, mul_smul, mul_smul, add_zero]

private theorem trivial_mul_splice (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : isTame N)
    (hN : N ≤ hyp 1 0)
    (rel : UniformGeometricApprox p (fun D x => X.spliceComm a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : MulGroupRing (ι → PrimeFieldClosure p)}
    (hχ : X.IsTrivialOn N (scaleChain χ (basisVector a))) : X.IsTrivialOn N (scaleChain (χ * additivityDefect s t) (basisVector b)) := by
  have H : X.IsTrivialOn N (scaleChain χ (basisVector a) + -scaleChain (χ * additivityDefect s t) (basisVector b)) := by
    have hz : (toFamily2 (basisVector 0) : Condition p m) ≤ hyp 1 a :=
      span_le_hyp_of_coord_eq_zero (Finsupp.single_eq_of_ne ha)
    unfold IsTrivialOn at hχ ⊢
    refine ((X.spliceComm_conj s t ha hb hab χ).box rel).symm.trans ?_
    refine (UniformGeometricApprox.of_eq2 fun D x => (ValPreservingAut.smul_box _ _ _).symm).trans
      ((hχ.smul (X.spliceComm a b s t)).trans ?_)
    refine (UniformGeometricApprox.of_eq2 fun D x => ?_).trans ((UniformGeometricApprox.refl2 fun _ _ => X.ζ (toFamily2 (basisVector 0))).box rel)
    rw [ValPreservingAut.smul_box, X.spliceComm_fix s t D x (.inl (Submodule.fg_span_singleton _)) hz]
  simpa using (IsTrivialOn.neg2 h hN H).add h hN hχ

private theorem spliceComm_chain_fix {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    UniformGeometricApprox p (fun D x => X.spliceComm (shiftedIndex m i) (shiftedIndex m (i + 1)) s t D x • X.ζ (chainModule p m))
      fun _ _ => X.ζ (chainModule p m) := by
  have hab : shiftedIndex m i ≠ shiftedIndex m (i + 1) := by unfold shiftedIndex; split <;> split <;> omega
  have exists_period_and_coordinate_data : isTame (twistedBlock i (shiftedIndex m i) (shiftedIndex m (i + 1)) 0 : Condition p m) :=
    .inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  rw [chainModule_split hi, X.zeta_sup_disjoint exists_period_and_coordinate_data (.inl (spanLines_fg _))
    ((Finsupp.disjoint_supported_supported (by simp)).mono (pairModule_le_supported _ _ _)
      (spanLines_le_supported _))]
  exact (UniformGeometricApprox.of_eq2 fun D x => ValPreservingAut.smul_box _ _ _).trans ((X.stable_cocycle hi hab s t hst).box
    (UniformGeometricApprox.of_eq2 fun D x => X.spliceComm_fix s t D x (.inl (spanLines_fg _)) (spanLines_le_hyp (by simp))))

end Step

private theorem trivial_chain_prod (s t : ℕ → ι → PrimeFieldClosure p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ}
    (hi : i ≤ m + 1) :
    X.IsTrivialOn (chainModule p m) (scaleChain (∏ j ∈ Finset.range i, additivityDefect (s j) (t j)) (basisVector (shiftedIndex m i))) := by
  induction i with
  | zero => rw [Finset.prod_range_zero]; exact X.trivial_one_first
  | succ i ih =>
    rw [Finset.prod_range_succ]
    exact X.trivial_mul_splice (s i) (t i) (by unfold shiftedIndex; split <;> omega) (by unfold shiftedIndex; split <;> omega)
      (by unfold shiftedIndex; split <;> split <;> omega) (.inl (spanLines_fg _)) (spanLines_le_hyp (by simp))
      (X.spliceComm_chain_fix (s i) (t i) (by omega) (h i)) (ih (by omega))

private theorem trivial_bot_of_chain {χ : MulGroupRing (ι → PrimeFieldClosure p)} (h : X.IsTrivialOn (chainModule p m) (scaleChain χ (basisVector 1))) :
    X.IsTrivialOn ⊥ (scaleChain χ (basisVector 1)) := by
  obtain ⟨c, hc⟩ := h
  refine UniformGeometricApprox.box ⟨c, hc.mono fun D hD i => X.controlled_approx_cancel_finset_lines 1 (Finset.Ico 2 (m + 3))
    (j := fun l => m + 3 - l) (fun l hl => by simp at hl; omega)
    (fun l hl => ?_) (fun l hl => ?_) (hD i)⟩
    (UniformGeometricApprox.refl2 _)
  all_goals
    have hTwoLeL : 2 ≤ l := (Finset.mem_Ico.1 hl).1
    have hlNeZero : l ≠ 0 := by omega
  · refine X.projectiveNumerator_over (W := hyp 1 l) (fun u hu => .inl ⟨Submodule.fg_span_singleton _,
      span_le_hyp_of_coord_eq_zero ?_⟩)
      (.inr ⟨cofinite_hyp 1 0, mem_hyp_one_iff.2 (Finsupp.single_eq_of_ne hlNeZero.symm)⟩)
      (fun t => by
        rw [scaleChain_apply]
        exact zsmul_mem (mem_hyp_one_iff.2 (Finsupp.single_eq_of_ne (show l ≠ 1 by omega))) _)
      D i
    simpa [Finsupp.erase_ne hlNeZero, Finsupp.single_eq_of_ne hlNeZero] using mem_hyp_one_iff.1 hu
  · exact Over.zeta (X := X) (.inl ⟨Submodule.fg_span_singleton _,
      span_le_hyp_of_coord_eq_zero (Finsupp.single_eq_of_ne hlNeZero)⟩)

theorem trivial_bot_prod (s t : Fin (m + 1) → ι → PrimeFieldClosure p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.IsTrivialOn ⊥ (scaleChain (∏ j, additivityDefect (s j) (t j)) (basisVector 1)) := by
  have e :=
    X.trivial_chain_prod (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ _ => h _ _) le_rfl
  rw [show shiftedIndex m (m + 1) = 1 by unfold shiftedIndex; split <;> omega, Finset.prod_range] at e
  simpa only [Fin.ofNat_val_eq_self] using X.trivial_bot_of_chain e

theorem packed_of_sub_mem_pow {χ χ' : MulGroupRing (ι → PrimeFieldClosure p)} (h : χ - χ' ∈ defectIdeal (ι → PrimeFieldClosure p) ^ (m + 1)) :
    UniformGeometricApprox p (X.projectiveNumerator (scaleChain χ (basisVector 1))) (X.projectiveNumerator (scaleChain χ' (basisVector 1))) := by
  have A : isTame (⊥ : Condition p m) := .inl Submodule.fg_bot
  have B : (⊥ : Condition p m) ≤ hyp 1 0 := bot_le
  have F : X.IsTrivialOn ⊥ (scaleChain (χ - χ') (basisVector 1)) := by
    have hc := pow_mem_closure_products m h
    generalize χ - χ' = z at hc ⊢
    induction hc using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨s, t, hst, rfl⟩ := hx; exact X.trivial_bot_prod s t hst
    | zero => rw [scaleChain_zero]; exact IsTrivialOn.topPath
    | add x y _ _ hx hy => rw [scaleChain_add]; exact hx.add A B hy
    | neg x _ hx => rw [scaleChain_neg]; exact hx.neg2 A B
  have S := IsTrivialOn.shift A B F (scaleChain χ' (basisVector 1))
  rw [← scaleChain_add, add_sub_cancel] at S
  simpa only [X.additionLawsExistIff.bot, box_zero] using S
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
