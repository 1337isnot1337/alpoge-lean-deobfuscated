/- Reading edition
Defines block-wise matrix action on coordinate vectors via an injective embedding, proves
functoriality and transvection formulas, and shows invertible block actions preserve
nondegeneracy and cone points.
-/

module

public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.Zeta.L.LocalRingMatrixTransvectionInduction
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

def blockMatrixAct {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R) (X : τ → R) :
    τ → R := by
  classical
  exact fun t => if h : ∃ x, e x = t then ∑ d, g h.choose.2 d * X (e (h.choose.1, d)) else X t

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

namespace BlockLinearAction

theorem blockAct_apply_mem {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g : Matrix Δ Δ R) (X : τ → R) (k : κ) (d : Δ) :
    blockMatrixAct e g X (e (k, d)) = ∑ d', g d d' * X (e (k, d')) := by
  have h : ∃ x, e x = e (k, d) := ⟨(k, d), rfl⟩
  have hc : h.choose = (k, d) := he h.choose_spec
  simp only [blockMatrixAct]
  rw [dif_pos h, hc]

theorem blockAct_apply_not_mem {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R)
    (X : τ → R) {t : τ} (ht : ¬∃ x, e x = t) : blockMatrixAct e g X t = X t := by
  simp only [blockMatrixAct]
  rw [dif_neg ht]

theorem blockAct_mul {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g h : Matrix Δ Δ R) (X : τ → R) : blockMatrixAct e (g * h) X = blockMatrixAct e g (blockMatrixAct e h X) := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    simp only [blockAct_apply_mem he, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · rw [blockAct_apply_not_mem e _ _ ht, blockAct_apply_not_mem e _ _ ht, blockAct_apply_not_mem e _ _ ht]

theorem blockAct_one {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (X : τ → R) : blockMatrixAct e (1 : Matrix Δ Δ R) X = X := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    rw [blockAct_apply_mem he]
    simp [Matrix.one_apply]
  · exact blockAct_apply_not_mem e _ _ ht

theorem blockAct_transvection_apply {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (α γ : Δ) (c : R) (X : τ → R) (k : κ) (d : Δ) :
    blockMatrixAct e (Matrix.transvection α γ c) X (e (k, d)) =
      if d = α then X (e (k, α)) + c * X (e (k, γ)) else X (e (k, d)) := by
  rw [blockAct_apply_mem he]
  split_ifs with hd
  · rw [hd]
    have h := Matrix.transvection_mul_apply_same (i := α) (j := γ) () c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h
  · have h := Matrix.transvection_mul_apply_of_ne (i := α) (j := γ) d () hd c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h

def blockActEquiv {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (g h : Matrix Δ Δ R) (hgh : g * h = 1) (hLeftInverse3 : h * g = 1) :
    (τ → R) ≃ (τ → R) where
  toFun := blockMatrixAct e g
  invFun := blockMatrixAct e h
  left_inv X := by
    show blockMatrixAct e h (blockMatrixAct e g X) = X
    rw [← blockAct_mul he, hLeftInverse3, blockAct_one he]
  right_inv X := by
    show blockMatrixAct e g (blockMatrixAct e h X) = X
    rw [← blockAct_mul he, hgh, blockAct_one he]

def transvectionEquiv2 {R τ : Type} [CommRing R] [DecidableEq τ] {a b : τ} (hab : a ≠ b) (c : R) :
    (τ → R) ≃ (τ → R) where
  toFun x := Function.update x a (x a + c * x b)
  invFun x := Function.update x a (x a - c * x b)
  left_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]

theorem nondegenerate_blockAct {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {g h : Matrix Δ Δ (ZMod (p ^ n))} (hgh : g * h = 1)
    (hLeftInverse3 : h * g = 1) {G : SampleDomain → τ → ZMod (p ^ n)} (hG : Uniform2 G) : Uniform2 fun ω => blockMatrixAct e g (G ω) := by
  have h' : Uniform2 fun ω => blockActEquiv he g h hgh hLeftInverse3 (G ω) := hG.comp (uniform_fibers_equiv _)
  exact h'

theorem cone_blockAct_diagonal (S : Scheme2 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, ZeroEstimates.IsDecreasingProfile n (A t)) (d : Δ → (ZMod (p ^ n))ˣ) {F : SampleDomain → τ → ZMod (p ^ n)} (hF : Uniform2 F) :
    ZeroEstimates.Cone.coneSum2 S n A (fun ω => blockMatrixAct e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) (F ω)) =
      ZeroEstimates.Cone.coneSum2 S n A F := by
  have hu : ∀ t, ∃ u : (ZMod (p ^ n))ˣ, ∀ X : τ → ZMod (p ^ n),
      blockMatrixAct e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) X t = u * X t := by
    intro t
    by_cases ht : ∃ x, e x = t
    · obtain ⟨⟨k, j⟩, rfl⟩ := ht
      refine ⟨d j, fun X => ?_⟩
      rw [blockAct_apply_mem he]
      simp [Matrix.diagonal_apply]
    · exact ⟨1, fun X => by rw [blockAct_apply_not_mem e _ _ ht]; simp⟩
  choose u hu using hu
  simp only [ZeroEstimates.Cone.coneSum2, hu]
  exact finsetBoxSum_congr fun t _ =>
    ZeroEstimates.Cone.layered_digit_sum_mul_unit S (hA t) (u t) (((nondegenerate_family_iff (E := fun α ω => F ω α)).1 hF).1 t)

theorem cone_blockAct_transvection (S : Scheme2 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, ZeroEstimates.IsDecreasingProfile n (A t)) (hAConstOnFibers : ∀ k d d', A (e (k, d)) = A (e (k, d'))) {α γ : Δ} (hαγ : α ≠ γ)
    (c : ZMod (p ^ n)) {F : SampleDomain → τ → ZMod (p ^ n)} (hF : Uniform2 F) :
    Uniform2 (fun ω => blockMatrixAct e (Matrix.transvection α γ c) (F ω)) ∧
      ZeroEstimates.Cone.coneSum2 S n A (fun ω => blockMatrixAct e (Matrix.transvection α γ c) (F ω)) = ZeroEstimates.Cone.coneSum2 S n A F := by
  set T := Matrix.transvection α γ c with hT
  suffices key : ∀ s : Finset τ, Uniform2 (fun ω t => if t ∈ s then blockMatrixAct e T (F ω) t else F ω t) ∧
      ZeroEstimates.Cone.coneSum2 S n A (fun ω t => if t ∈ s then blockMatrixAct e T (F ω) t else F ω t) = ZeroEstimates.Cone.coneSum2 S n A F by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hF, by simp⟩
  | @insert t0 s hScalarCondition ih =>
    obtain ⟨hU, hM⟩ := ih
    set modifiedF : SampleDomain → τ → ZMod (p ^ n) := fun ω t => if t ∈ s then blockMatrixAct e T (F ω) t else F ω t with hSizeBound19
    by_cases hk : ∃ k, e (k, α) = t0
    · obtain ⟨k, rfl⟩ := hk
      have hα : ∀ ω, blockMatrixAct e T (F ω) (e (k, α)) = F ω (e (k, α)) + c * F ω (e (k, γ)) := fun ω => by
        rw [hT, blockAct_transvection_apply he, if_pos rfl]
      have hγ : ∀ ω, blockMatrixAct e T (F ω) (e (k, γ)) = F ω (e (k, γ)) := fun ω => by
        rw [hT, blockAct_transvection_apply he, if_neg hαγ.symm]
      have hENe : e (k, α) ≠ e (k, γ) := fun h => hαγ (congrArg Prod.snd (he h))
      have hDataZ : (fun ω t => if t ∈ insert (e (k, α)) s then blockMatrixAct e T (F ω) t else F ω t) =
          fun ω => Function.update (modifiedF ω) (e (k, α)) (modifiedF ω (e (k, α)) + c * modifiedF ω (e (k, γ))) := by
        funext ω t
        by_cases hDistinct : t = e (k, α)
        · subst hDistinct
          simp [hSizeBound19, hScalarCondition, hα, hγ]
        · simp [hSizeBound19, Function.update_of_ne hDistinct, Finset.mem_insert, hDistinct]
      have hst : ∀ m, ∀ μ ∈ admissibleWindow p, A (e (k, α)) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (e (k, γ)) m μ := by
        intro m μ _
        rw [hAConstOnFibers k α γ]
        simp
      have hCone := ZeroEstimates.Cone.cone_update_eq S hA hENe 0 hst 1 c hU
      simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at hCone
      have hU' : Uniform2 fun ω => transvectionEquiv2 hENe c (modifiedF ω) := hU.comp (uniform_fibers_equiv _)
      rw [hDataZ]
      exact ⟨hU', hCone.trans hM⟩
    · have hDataZ : (fun ω t => if t ∈ insert t0 s then blockMatrixAct e T (F ω) t else F ω t) = modifiedF := by
        funext ω t
        by_cases hDistinct : t = t0
        · subst hDistinct
          have hfix : blockMatrixAct e T (F ω) t = F ω t := by
            by_cases hx : ∃ x, e x = t
            · obtain ⟨⟨k, d⟩, rfl⟩ := hx
              have hd : d ≠ α := fun hd => hk ⟨k, by rw [hd]⟩
              rw [hT, blockAct_transvection_apply he, if_neg hd]
            · exact blockAct_apply_not_mem e _ _ hx
          simp [hSizeBound19, hScalarCondition, hfix]
        · simp [hSizeBound19, Finset.mem_insert, hDistinct]
      rw [hDataZ]
      exact ⟨hU, hM⟩

end BlockLinearAction

theorem cone_blockAct_unit (S : Scheme2 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0} (hA : ∀ t, ZeroEstimates.IsDecreasingProfile n (A t))
    (hAConstOnFibers : ∀ k d d', A (e (k, d)) = A (e (k, d'))) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : SampleDomain → τ → ZMod (p ^ n)} (hF : Uniform2 F) :
    ZeroEstimates.Cone.coneSum2 S n A (fun ω => blockMatrixAct e (g : Matrix Δ Δ (ZMod (p ^ n))) (F ω)) = ZeroEstimates.Cone.coneSum2 S n A F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    congr 1
    funext ω
    exact Subsingleton.elim _ _
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  haveI : IsLocalRing (ZMod (p ^ n)) :=
    IsLocalRing.of_surjective (PadicInt.toZModPow (p := p) n) (ZMod.ringHom_surjective _)
  have key := BlockLinearAction.matrix_units_transvection_induction (R := ZMod (p ^ n)) (Δ := Δ)
    (fun g => ∀ G : SampleDomain → τ → ZMod (p ^ n), Uniform2 G →
      Uniform2 (fun ω => blockMatrixAct e g (G ω)) ∧ ZeroEstimates.Cone.coneSum2 S n A (fun ω => blockMatrixAct e g (G ω)) = ZeroEstimates.Cone.coneSum2 S n A G)
    (fun d G hG => ⟨BlockLinearAction.nondegenerate_blockAct he (h := Matrix.diagonal fun i => ((d i)⁻¹ : (ZMod (p ^ n))ˣ))
        (by simp [Matrix.diagonal_mul_diagonal]) (by simp [Matrix.diagonal_mul_diagonal]) hG,
      BlockLinearAction.cone_blockAct_diagonal S he hA d hG⟩)
    (fun g α γ c hαγ ih G hG => by
      obtain ⟨h1, h2⟩ := ih G hG
      obtain ⟨h3, h4⟩ := BlockLinearAction.cone_blockAct_transvection S he hA hAConstOnFibers hαγ c h1
      simp only [BlockLinearAction.blockAct_mul he]
      exact ⟨h3, h4.trans h2⟩) g
  exact (key F hF).2

theorem cone_mulVec_unit (S : Scheme2 D) {n : ℕ} {κ Δ : Type} [Fintype κ] [DecidableEq κ] [Fintype Δ] [DecidableEq Δ]
    {b : κ → ℕ → ℝ → ℝ≥0} (hb : ∀ k, ZeroEstimates.IsDecreasingProfile n (b k)) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : SampleDomain → κ × Δ → ZMod (p ^ n)} (hF : Uniform2 F) :
    ZeroEstimates.Cone.coneSum2 S n (fun x : κ × Δ => b x.1) (fun ω (x : κ × Δ) => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * F ω (x.1, d)) =
      ZeroEstimates.Cone.coneSum2 S n (fun x : κ × Δ => b x.1) F := by
  have h := cone_blockAct_unit S (e := (id : κ × Δ → κ × Δ)) Function.injective_id (A := fun x : κ × Δ => b x.1)
    (fun x => hb x.1) (fun _ _ _ => rfl) g hF
  have hg : ∀ X : κ × Δ → ZMod (p ^ n), blockMatrixAct (id : κ × Δ → κ × Δ) (g : Matrix Δ Δ (ZMod (p ^ n))) X =
      fun x => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * X (x.1, d) := by
    intro X
    funext x
    simpa using BlockLinearAction.blockAct_apply_mem (e := (id : κ × Δ → κ × Δ)) Function.injective_id
      (g : Matrix Δ Δ (ZMod (p ^ n))) X x.1 x.2
  simpa only [hg] using h

end ZetaTheory.GridApproximation
