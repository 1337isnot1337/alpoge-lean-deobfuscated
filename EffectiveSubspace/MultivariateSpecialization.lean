import RationalAbc.Membership.BinaryForms
import RationalAbc.Membership.Weights
import RationalAbc.WeightedPoint.Vanishing

/-!
# Multivariate Specialization in Witt Coordinate Null Filtrations

Standalone reading edition of the `P.M20152` subtree from project 11:
- `P.M88377` (lines 9–41): `productNullFiltration`, `specializationWeightBound`, and
  `MultivariateSpecializationSpec`
- `P.M33011` (lines 11–203): degree-to-weight transfer for `liftForm` and inductive chain membership
  for `nullFiltration`
- `P.M20152` (lines 13–459): iterative specialization of binary forms `(h i)` into monomials
  `X (cc, i) ^ e i` modulo linear relations, proving `multivariateSpecializationSpec`
-/

open scoped BigOperators
open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Product Null Filtration and Specialization Spec (`P.M88377`) -/

-- Project 11 · P.M88377 · lines 9–41
def productNullFiltration (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : WittFamily p (κ × Fin d) (WittCoordinatePolynomial K fun _ : ι × Fin d => m + 1))
    (slotIdx : ℕ → ι) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (WittCoordinatePolynomial K fun _ : ι × Fin d => m + 1) :=
  nullFiltration (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, liftForm p _ K (X (slotIdx j, i))) ^ g j)

def specializationWeightBound (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => specializationWeightBound d κ G (j + 1) + κ + (d - 1) * G (j + 2)

def MultivariateSpecializationSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι]
    (d m k kStep kBound kY : ℕ)
    (r : WittFamily p (κ × Fin d) (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι × Fin d => m + 1))
    (slotIdx : ℕ → ι) (τ : ι → ℝ) (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ)
    (Y : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι × Fin d => m + 1)
    (γY : ℝ) (h : Fin d → MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → slotIdx j = cc ∧ g j = G (j + 1) ∧
      γY + max (τ a) (τ cc) * specializationWeightBound d kBound G (j + 1) ≤ γ j) →
    kY + 4 * (specializationWeightBound d kBound G (d + 1) + G (d + 1) + kBound + 2) ≤ kStep →
    2 * kStep ≤ k →
    (∀ i, liftForm p _ (PrimeFieldClosure p) (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ :
        PrimeFieldClosure p)) ∈
      relationSpace p (PrimeFieldClosure p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ kBound) →
    Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeFieldClosure p) 1 kY →
    Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeFieldClosure p) (fun x => τ x.1) γY →
    Y * liftForm p _ (PrimeFieldClosure p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (productNullFiltration p (PrimeFieldClosure p) d m k r slotIdx τ γ g 1 ⊔
        relationSpace p (PrimeFieldClosure p) (m + 1) k r) *
        weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeFieldClosure p) 1 kStep →
    ∃ e : Fin d → ℕ, Y * liftForm p _ (PrimeFieldClosure p) (∏ i, X (cc, i) ^ e i) ∈
      productNullFiltration p (PrimeFieldClosure p) d m k r slotIdx τ γ g (d + 1)

/-! ## Weight Transfer and Null Filtration Chain (`P.M33011`) -/

section Degrees

variable {p : ℕ} [Fact p.Prime] {σ : Type} {dep : σ → ℕ} {K : Type} [Field K] {ω : σ → ℝ}

-- Project 11 · P.M33011 · lines 11–62
omit [Fact (Nat.Prime p)] in
private theorem weightAtMost_mono' {Q : WittCoordinatePolynomial K dep} {a b : ℝ}
    (hQ : Q ∈ weightAtMost p dep K ω a) (h : a ≤ b) :
    Q ∈ weightAtMost p dep K ω b :=
  mem_weightAtMost_iff.2 fun x hx => (mem_weightAtMost_iff.1 hQ x hx).trans h

omit [Fact (Nat.Prime p)] in
private theorem one_mem_weightAtMost : (1 : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, map_zero]

private theorem pow_mem_weightAtMost' {Q : WittCoordinatePolynomial K dep} {a : ℝ}
    (hQ : Q ∈ weightAtMost p dep K ω a) (n : ℕ) :
    Q ^ n ∈ weightAtMost p dep K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_weightAtMost
  | succ n ih =>
    rw [pow_succ]
    exact weightAtMost_mono' (mul_mem_weightAtMost ih hQ) (le_of_eq (by push_cast; ring))

private theorem finsetProd_mem_weightAtMost {ι : Type} (s : Finset ι) (f : ι → WittCoordinatePolynomial K dep)
    (a : ι → ℝ) (h : ∀ i ∈ s, f i ∈ weightAtMost p dep K ω (a i)) :
    ∏ i ∈ s, f i ∈ weightAtMost p dep K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_weightAtMost
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weightAtMost (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem aeval_mem_weightAtMost {τ : Type} (y : τ → WittCoordinatePolynomial K dep) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ v, y v ∈ weightAtMost p dep K ω w) (f : MvPolynomial τ K) :
    aeval y f ∈ weightAtMost p dep K ω (w * f.totalDegree) := by
  have e : aeval y f = ∑ a ∈ f.support, aeval y (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  have hmem : (a.prod fun i k => y i ^ k) ∈ weightAtMost p dep K ω (∑ i ∈ a.support, (a i : ℝ) * w) :=
    finsetProd_mem_weightAtMost _ _ _ fun i _ => pow_mem_weightAtMost' (hy i) (a i)
  refine Submodule.smul_mem _ _ (weightAtMost_mono' hmem ?_)
  have h1 := le_totalDegree ha
  rw [Finsupp.sum] at h1
  have hdeg : (∑ i ∈ a.support, (a i : ℝ)) ≤ f.totalDegree := by exact_mod_cast h1
  have h2 : ∑ i ∈ a.support, (a i : ℝ) * w = w * ∑ i ∈ a.support, (a i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]
  exact mul_le_mul_of_nonneg_left hdeg hw

end Degrees

section LiftFormWeight

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {K : Type} [Field K]
  {ω : σ → ℝ}

-- Project 11 · P.M33011 · lines 71–119
omit [Fintype σ] [DecidableEq σ] in
private theorem liftForm_X_mem_weightAtMost (l : σ) :
    liftForm p (fun _ : σ => m + 1) K (X l) ∈ weightAtMost p (fun _ : σ => m + 1) K ω (ω l) := by
  have e : liftForm p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : WittCoordIdx fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [liftForm, aeval_X, ← X_pow_eq_monomial]
    simp only [wittVariables, WittVector.coeff_mk]
    rw [dite_eq_left (Nat.succ_pos m)]
    rfl
  rw [e]
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l := by
    rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
    field_simp
  have hw := Finsupp.weight_single (fun v : WittCoordIdx (fun _ : σ => m + 1) => ω v.1.1 * coordWeight p v)
    (⟨(l, 0), Nat.succ_pos m⟩ : WittCoordIdx fun _ : σ => m + 1) (p ^ m)
  rw [nsmul_eq_mul] at hw
  exact (hw.trans key).le

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
private theorem liftForm_eq_aeval :
    liftForm p (fun _ : σ => m + 1) K = aeval fun l => liftForm p (fun _ : σ => m + 1) K (X l) :=
  algHom_ext fun l => by rw [aeval_X]

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
private theorem liftForm_C (c : K) : liftForm p (fun _ : σ => m + 1) K (C c) = algebraMap K _ c := by
  rw [← (liftForm p (fun _ : σ => m + 1) K).commutes c, MvPolynomial.algebraMap_eq]

omit [Fintype σ] [DecidableEq σ] in
private theorem liftForm_mem_weightAtMost {w : ℝ} (hw : 0 ≤ w) (hω : ∀ l, ω l ≤ w) (f : MvPolynomial σ K) :
    liftForm p (fun _ : σ => m + 1) K f ∈ weightAtMost p (fun _ : σ => m + 1) K ω (w * f.totalDegree) := by
  rw [liftForm_eq_aeval]
  exact aeval_mem_weightAtMost _ hw (fun v => weightAtMost_mono' (liftForm_X_mem_weightAtMost v) (hω v)) f

omit [Fintype σ] [DecidableEq σ] in
private theorem liftForm_rename_mem_weightAtMost {τ : Type} {w : ℝ} (hw : 0 ≤ w) (f : τ → σ) (hf : ∀ v, ω (f v) ≤ w)
    (P : MvPolynomial τ K) :
    liftForm p (fun _ : σ => m + 1) K (rename f P) ∈
      weightAtMost p (fun _ : σ => m + 1) K ω (w * P.totalDegree) := by
  rw [liftForm_eq_aeval, aeval_rename]
  exact aeval_mem_weightAtMost _ hw (fun v => weightAtMost_mono' (liftForm_X_mem_weightAtMost (f v)) (hf v)) P

omit [Fintype σ] [DecidableEq σ] in
private theorem liftForm_mem_weightAtMost_of_totalDegree (f : MvPolynomial σ K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    liftForm p (fun _ : σ => m + 1) K f ∈ weightAtMost p (fun _ : σ => m + 1) K 1 (N : ℝ) := by
  refine weightAtMost_mono' (liftForm_mem_weightAtMost zero_le_one (fun _ => le_rfl) f) ?_
  rw [one_mul]
  exact_mod_cast hf

end LiftFormWeight

section Chain

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : WittFamily p κ (WittCoordinatePolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → WittCoordinatePolynomial K fun _ : ι => n}

-- Project 11 · P.M33011 · lines 127–201
private theorem mul_le_mul_submodule {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

omit [Fact p.Prime] in
private theorem mem_nullFiltration_succ {j : ℕ} {x : WittCoordinatePolynomial K fun _ : ι => n}
    (h1 : x ∈ weightAtMost p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ weightAtMost p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ relationSpace p K n k rr ⊔
        nullFiltration p K n k rr τ γ U j) *
      weightAtMost p (fun _ : ι => n) K 1 k) :
    x ∈ nullFiltration p K n k rr τ γ U (j + 1) := by
  rw [nullFiltration]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

private theorem nullFiltration_chain {d kStep : ℕ} (F : ℕ → WittCoordinatePolynomial K fun _ : ι => n)
    (hd : 1 ≤ d) (hk : 2 * kStep ≤ k)
    (h0 : F 0 ∈
      (nullFiltration p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) *
        weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔
      Submodule.span K {F j}) * weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ))
    (hw : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) ∧
      F j ∈ weightAtMost p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ nullFiltration p K n k rr τ γ U (d + 1) := by
  have hkStepLe : (kStep : ℝ) ≤ k := by exact_mod_cast (by omega : kStep ≤ k)
  have h2 : (kStep : ℝ) + kStep ≤ k := by exact_mod_cast (by omega : kStep + kStep ≤ k)
  have hD : weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ) ≤
      weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) :=
    fun _ hx => weightAtMost_mono' hx hkStepLe
  have hkStepSq : weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ) *
      weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ) ≤
      weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) :=
    Submodule.mul_le.2 fun _ hQ _ hR => weightAtMost_mono' (mul_mem_weightAtMost hQ hR) h2
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ nullFiltration p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjle
      obtain ⟨hwt1, hwtτ⟩ := hw (j + 1) (by omega) hjle
      refine mem_nullFiltration_succ hwt1 hwtτ fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔
            nullFiltration p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : relationSpace p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔
            nullFiltration p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : nullFiltration p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔
            nullFiltration p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔
            nullFiltration p K n k rr τ γ U (j + 1)) *
            weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (nullFiltration p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) *
                weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ)
              ≤ (nullFiltration p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) *
                  weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ) *
                  weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ) :=
                mul_le_mul_submodule hs0 le_rfl
            _ = (nullFiltration p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) *
                  (weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ) *
                    weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ)) :=
                mul_assoc _ _ _
            _ ≤ _ := mul_le_mul_submodule (sup_le hC hB) hkStepSq
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔
                nullFiltration p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact mul_le_mul_submodule hs1 hD
      have hStep : (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔
          Submodule.span K {F j}) *
          weightAtMost p (fun _ : ι => n) K 1 (kStep : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔
            nullFiltration p K n k rr τ γ U (j + 1)) *
            weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (mul_le_mul_submodule hA hD) (mul_le_mul_submodule hB hD)) hF
      exact hStep (hs j (by omega) f)
  exact key d hd le_rfl

end Chain

/-! ## Binary Elimination Step and Full Multivariate Specialization (`P.M20152`) -/

section BinaryStep

variable {K : Type} [Field K] {σ : Type}

-- Project 11 · P.M20152 · lines 13–101
private theorem totalDegree_finsetSum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

private theorem monomial_choose_totalDegree (s t : σ) {G k : ℕ} (hk : k ≤ G) :
    (X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K)).totalDegree ≤ G := by
  have h1 := totalDegree_mul (X s ^ k * X t ^ (G - k) : MvPolynomial σ K) (G.choose k : MvPolynomial σ K)
  have h2 := totalDegree_mul (X s ^ k : MvPolynomial σ K) (X t ^ (G - k))
  have h3 : ((G.choose k : ℕ) : MvPolynomial σ K).totalDegree = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  simp only [totalDegree_X_pow] at h2
  omega

private theorem linear_pair_totalDegree (s x t y : σ) :
    (X s * X x + X t * X y : MvPolynomial σ K).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_ <;> simp

private theorem elim_binary_identity (h : MvPolynomial (Fin 2) K) {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (x y s t : σ) (M : K) (G : ℕ) :
    ∃ Q₁ Q₂ Q₃ : MvPolynomial σ K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      Q₃.totalDegree ≤ 2 * G + δ ∧
      C (M ^ G) * X y ^ δ = aeval ![X x, X y] h * Q₁ + X y ^ G * Q₂ + (X s * X x + X t * X y - C M) * Q₃ := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * X 1 ^ (G - k)) = h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * X 1 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul
          (isHomogeneous_X_pow (R := K) (1 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := decompose_Y_multiple h0 hh hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  have hren : rename ![x, y] h = aeval ![X x, X y] h := by
    have : (rename ![x, y] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial σ K) = aeval ![X x, X y] :=
      algHom_ext fun j => by fin_cases j <;> simp
    exact DFunLike.congr_fun this h
  set L : MvPolynomial σ K := X s * X x + X t * X y with hL
  have hsum : aeval ![X x, X y] h * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₁ k)) +
      X y ^ G * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₂ k)) =
      X y ^ δ * L ^ G := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hL, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := congrArg (rename ![x, y]) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [map_mul, map_add, map_pow, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one, hren] at hk'
    linear_combination (-(X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K))) * hk'
  have hg : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)) * (L - C M) = L ^ G - C M ^ G :=
    geom_sum₂_mul _ _ _
  have hL2 : L.totalDegree ≤ 2 := linear_pair_totalDegree s x t y
  have hD : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)).totalDegree ≤ 2 * G := by
    refine totalDegree_finsetSum_le _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 := totalDegree_mul (L ^ i) (C M ^ (G - 1 - i))
    have e2 := totalDegree_pow L i
    have hCM := totalDegree_pow (C M : MvPolynomial σ K) (G - 1 - i)
    rw [totalDegree_C, mul_zero] at hCM
    have hi2 := Nat.mul_le_mul_left i hL2
    omega
  refine ⟨∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) *
      rename ![x, y] (q₁ k),
    ∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) *
      rename ![x, y] (q₂ k),
    -(X y ^ δ * ∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)), ?_, ?_, ?_, ?_⟩
  · refine totalDegree_finsetSum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (monomial_choose_totalDegree s t hk')
      ((totalDegree_rename_le _ _).trans (h₁ k).totalDegree_le)).trans (by omega))
  · refine totalDegree_finsetSum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (monomial_choose_totalDegree s t hk')
      ((totalDegree_rename_le _ _).trans (h₂ k).totalDegree_le)).trans (by omega))
  · rw [totalDegree_neg]
    have := totalDegree_mul (X y ^ δ : MvPolynomial σ K) (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i))
    rw [totalDegree_X_pow] at this
    omega
  · rw [map_pow]
    linear_combination (-1 : MvPolynomial σ K) * hsum + X y ^ δ * hg

end BinaryStep

-- Project 11 · P.M20152 · lines 104–136
private theorem specializationWeightBound_sum_le (d kBound : ℕ) (G : ℕ → ℕ) (n : ℕ) :
    d * kBound + ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) ≤ specializationWeightBound d kBound G (n + 1) := by
  induction n with
  | zero => simp [specializationWeightBound]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    show _ ≤ specializationWeightBound d kBound G (n + 1) + kBound + (d - 1) * G (n + 2)
    omega

private theorem specializationWeightBound_mono (d kBound : ℕ) (G : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    specializationWeightBound d kBound G (a + 1) ≤ specializationWeightBound d kBound G (b + 1) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine ih.trans ?_
    show _ ≤ specializationWeightBound d kBound G (b + 1) + kBound + (d - 1) * G (b + 2)
    omega

private theorem specializationWeightBound_finset_sum (d kBound : ℕ) (G : ℕ → ℕ) {n : ℕ} (hn : n ≤ d) :
    ∑ i : Fin d, (kBound + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0) ≤
      specializationWeightBound d kBound G (n + 1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e1 := Fin.sum_univ_eq_sum_range (fun i => if i < n then (d - 1) * G (i + 2) else 0) d
  rw [e1]
  have hs : ∑ i ∈ Finset.range d, (if i < n then (d - 1) * G (i + 2) else 0) =
      ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact specializationWeightBound_sum_le d kBound G n

section StageProduct

variable {K : Type} [Field K] {d : ℕ}

-- Project 11 · P.M20152 · lines 141–337
private def diagForm (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K) (h i)

private def complementMonomial (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  X (i, 1) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (i', 1)) ^ G ((i : ℕ) + 2)

private def stageFactor' (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) (i : Fin d) :
    MvPolynomial (Fin d × Fin 2) K :=
  if n ≤ (i : ℕ) then diagForm h i else complementMonomial δ G i

private def stageProd (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (Fin d × Fin 2) K :=
  ∏ i, stageFactor' h δ G n i

private theorem diagForm_totalDegree (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ)
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (i : Fin d) : (diagForm h i).totalDegree ≤ δ i := by
  have H : (diagForm h i).IsHomogeneous (1 * δ i) := by
    unfold diagForm
    rw [aeval_def]
    refine (hh i).eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
  rw [one_mul] at H
  exact H.totalDegree_le

private theorem finsetProd_X_totalDegree {σ ι : Type} (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (X (f i) : MvPolynomial σ K)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

private theorem complementMonomial_totalDegree (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    (complementMonomial (K := K) δ G i).totalDegree ≤ δ i + (d - 1) * G ((i : ℕ) + 2) := by
  unfold complementMonomial
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans ?_
    have h1 := finsetProd_X_totalDegree (K := K) (Finset.univ.erase i) (fun i' : Fin d => (i', (1 : Fin 2)))
    have h2 : (Finset.univ.erase i).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1

private theorem stageFactor'_totalDegree {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ)
    {kBound : ℕ} (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ kBound) (n : ℕ) (i : Fin d) :
    (stageFactor' h δ G n i).totalDegree ≤ kBound + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0 := by
  unfold stageFactor'
  by_cases hni : n ≤ (i : ℕ)
  · rw [ite_eq_left hni, ite_eq_right (by omega), add_zero]
    exact (diagForm_totalDegree h δ hh i).trans (hδ i)
  · rw [ite_eq_right hni, ite_eq_left (by omega)]
    exact (complementMonomial_totalDegree δ G i).trans (by have := hδ i; omega)

private theorem stageProd_totalDegree {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ)
    {kBound : ℕ} (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ kBound) {n : ℕ} (hn : n ≤ d) :
    (stageProd h δ G n).totalDegree ≤ specializationWeightBound d kBound G (n + 1) := by
  unfold stageProd
  exact ((totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ => stageFactor'_totalDegree G hh hδ n i)).trans
    (specializationWeightBound_finset_sum d kBound G hn)

private theorem stageProd_step_split (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ)
    {j : ℕ} (hj : j < d) :
    stageProd h δ G j = diagForm h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, stageFactor' h δ G j i ∧
    stageProd h δ G (j + 1) =
      complementMonomial δ G ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, stageFactor' h δ G j i := by
  constructor
  · rw [stageProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    simp [stageFactor']
  · rw [stageProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [stageFactor']
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hne : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [stageFactor']
      by_cases h1 : j ≤ (i : ℕ)
      · rw [ite_eq_left (by omega), ite_eq_left h1]
      · rw [ite_eq_right (by omega), ite_eq_right h1]

variable {ι : Type}

private def prodIdxMap (a cc : ι) : Fin d × Fin 2 → ι × Fin d := fun q => (![a, cc] q.2, q.1)

private def stageProdRenamed (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ)
    (n : ℕ) : MvPolynomial (ι × Fin d) K :=
  rename (prodIdxMap a cc) (stageProd h δ G n)

private theorem rename_diagForm (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (prodIdxMap a cc) (diagForm h i) = aeval ![X (a, i), X (cc, i)] (h i) := by
  have : (rename (prodIdxMap a cc)).comp
      (aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K)) =
      (aeval ![X (a, i), X (cc, i)] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (ι × Fin d) K) :=
    algHom_ext fun b => by fin_cases b <;> simp [prodIdxMap]
  exact DFunLike.congr_fun this (h i)

private theorem rename_complementMonomial (a cc : ι) (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    rename (prodIdxMap a cc) (complementMonomial (K := K) δ G i) =
      X (cc, i) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (cc, i')) ^ G ((i : ℕ) + 2) := by
  simp [complementMonomial, prodIdxMap, map_prod]

private theorem stageProdRenamed_zero (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ)
    (G : ℕ → ℕ) :
    stageProdRenamed a cc h δ G 0 = ∏ i, aeval ![X (a, i), X (cc, i)] (h i) := by
  unfold stageProdRenamed stageProd
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [stageFactor', ite_eq_left (Nat.zero_le _), rename_diagForm]

private theorem stageProdRenamed_end (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ)
    (G : ℕ → ℕ) :
    ∃ e : Fin d → ℕ, stageProdRenamed a cc h δ G d = ∏ i, X (cc, i) ^ e i := by
  let P : MvPolynomial (ι × Fin d) K → Prop := fun f => ∃ e : Fin d → ℕ, f = ∏ i, X (cc, i) ^ e i
  have hmul : ∀ f g, P f → P g → P (f * g) := by
    rintro f g ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
    exact ⟨e₁ + e₂, by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]⟩
  have h1 : P 1 := ⟨0, by simp⟩
  have hpow : ∀ f (n : ℕ), P f → P (f ^ n) := by
    rintro f n ⟨e, rfl⟩
    exact ⟨fun i => e i * n, by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm⟩
  have hX : ∀ i : Fin d, P (X (cc, i)) := by
    intro i
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hprod : ∀ s : Finset (Fin d), P (∏ i ∈ s, X (cc, i)) :=
    fun s => Finset.prod_induction _ P hmul h1 fun i _ => hX i
  show P (stageProdRenamed a cc h δ G d)
  unfold stageProdRenamed stageProd
  rw [map_prod]
  refine Finset.prod_induction _ P hmul h1 fun i _ => ?_
  rw [stageFactor', ite_eq_right (not_le.2 i.isLt), rename_complementMonomial]
  exact hmul _ _ (hpow _ _ (hX i)) (hpow _ _ (hprod _))

private theorem step_ideal_identity (a cc s₀ t₀ : ι) {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ}
    (G : ℕ → ℕ) (M : K) {kBound : ℕ} (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ kBound)
    {j : ℕ} (hj : j < d) :
    ∃ A B Cpoly : MvPolynomial (ι × Fin d) K,
      A.totalDegree ≤ (d - 1) * G (j + 2) + 2 * G (j + 2) ∧
      B.totalDegree ≤ specializationWeightBound d kBound G (j + 1) + (G (j + 2) + kBound) ∧
      Cpoly.totalDegree ≤
        specializationWeightBound d kBound G (j + 1) + (d - 1) * G (j + 2) + (2 * G (j + 2) + kBound) ∧
      C (M ^ G (j + 2)) * stageProdRenamed a cc h δ G (j + 1) = stageProdRenamed a cc h δ G j * A +
        (∏ i, X (cc, i)) ^ G (j + 2) * B +
        (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M) * Cpoly := by
  obtain ⟨hF, hM'⟩ := stageProd_step_split h δ G hj
  set i0 : Fin d := ⟨j, hj⟩ with hi0
  obtain ⟨Q₁, Q₂, Q₃, d1, d2, d3, hE⟩ := elim_binary_identity (h i0) (hh i0).1 (hh i0).2.1
    (a, i0) (cc, i0) (s₀, i0) (t₀, i0) M (G (j + 2))
  set R := ∏ i ∈ Finset.univ.erase i0, stageFactor' h δ G j i with hR
  set C' : MvPolynomial (ι × Fin d) K := (∏ i' ∈ Finset.univ.erase i0, X (cc, i')) ^ G (j + 2) with hC'
  have hProd : (X (cc, i0) : MvPolynomial (ι × Fin d) K) ^ G (j + 2) * C' = (∏ i, X (cc, i)) ^ G (j + 2) := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G (j + 2)) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (cc, i) : MvPolynomial (ι × Fin d) K)) (Finset.mem_univ i0))
  have hM : rename (prodIdxMap a cc) (complementMonomial (K := K) δ G i0) = X (cc, i0) ^ δ i0 * C' :=
    rename_complementMonomial a cc δ G i0
  have hid : C (M ^ G (j + 2)) * stageProdRenamed a cc h δ G (j + 1) =
      stageProdRenamed a cc h δ G j * (C' * Q₁) +
      (∏ i, X (cc, i)) ^ G (j + 2) * (rename (prodIdxMap a cc) R * Q₂) +
      (X (s₀, i0) * X (a, i0) + X (t₀, i0) * X (cc, i0) - C M) *
        (rename (prodIdxMap a cc) R * C' * Q₃) := by
    unfold stageProdRenamed
    rw [hM', hF, map_mul, map_mul, hM, rename_diagForm]
    linear_combination (rename (prodIdxMap a cc) R * C') * hE + (rename (prodIdxMap a cc) R * Q₂) * hProd
  have hRdeg : R.totalDegree ≤ specializationWeightBound d kBound G (j + 1) :=
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      stageFactor'_totalDegree G (fun i => (hh i).2.1) (fun i => (hh i).2.2) j i).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)))).trans
      (specializationWeightBound_finset_sum d kBound G hj.le)
  have hRenRdeg := (totalDegree_rename_le (prodIdxMap a cc) R).trans hRdeg
  have hC'deg : C'.totalDegree ≤ (d - 1) * G (j + 2) := by
    refine (totalDegree_pow _ _).trans ?_
    have h1 := finsetProd_X_totalDegree (K := K) (Finset.univ.erase i0) (fun i' : Fin d => (cc, i'))
    have h2 : (Finset.univ.erase i0).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1
  have hδ := (hh i0).2.2
  refine ⟨C' * Q₁, rename (prodIdxMap a cc) R * Q₂, rename (prodIdxMap a cc) R * C' * Q₃, ?_, ?_, ?_, hid⟩
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)
  · have e1 := totalDegree_mul (rename (prodIdxMap a cc) R * C') Q₃
    have e2 := totalDegree_mul (rename (prodIdxMap a cc) R) C'
    omega

end StageProduct

-- Project 11 · P.M20152 · lines 340–444
private theorem multivariateSpecialization_aux {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] {d m k kStep kBound kY : ℕ}
    {r : WittFamily p (κ × Fin d) (WittCoordinatePolynomial K fun _ : ι × Fin d => m + 1)}
    {slotIdx : ℕ → ι} {τ : ι → ℝ} {γ : ℕ → ℝ} {g G : ℕ → ℕ} {a cc s₀ t₀ : ι} {M₀ : K}
    {Y : WittCoordinatePolynomial K fun _ : ι × Fin d => m + 1} {γY : ℝ}
    {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ}
    (hd : 1 ≤ d) (hM : M₀ ≠ 0) (hτ : ∀ x, 0 ≤ τ x)
    (hst : ∀ j, 1 ≤ j → j ≤ d → slotIdx j = cc ∧ g j = G (j + 1) ∧
      γY + max (τ a) (τ cc) * specializationWeightBound d kBound G (j + 1) ≤ γ j)
    (hkStep : kY + 4 * (specializationWeightBound d kBound G (d + 1) + G (d + 1) + kBound + 2) ≤ kStep)
    (hk : 2 * kStep ≤ k)
    (hrel : ∀ i, liftForm p _ K (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C M₀) ∈
      relationSpace p K (m + 1) k r)
    (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ kBound)
    (hY1 : Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 kY)
    (hYτ : Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) γY)
    (hInit : Y * liftForm p _ K (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (productNullFiltration p K d m k r slotIdx τ γ g 1 ⊔ relationSpace p K (m + 1) k r) *
        weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 kStep) :
    ∃ e : Fin d → ℕ, Y * liftForm p _ K (∏ i, X (cc, i) ^ e i) ∈
      productNullFiltration p K d m k r slotIdx τ γ g (d + 1) := by
  obtain ⟨e, he⟩ := stageProdRenamed_end (K := K) a cc h δ G
  refine ⟨e, ?_⟩
  rw [← he]
  have hmax : 0 ≤ max (τ a) (τ cc) := le_max_of_le_left (hτ a)
  have hτle : ∀ v : Fin d × Fin 2, (fun x : ι × Fin d => τ x.1) (prodIdxMap a cc v) ≤ max (τ a) (τ cc) := by
    rintro ⟨i, b⟩
    fin_cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hBounds : ∀ n, 1 ≤ n → n ≤ d →
      Y * liftForm p _ K (stageProdRenamed a cc h δ G n) ∈
        weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 (k : ℝ) ∧
      Y * liftForm p _ K (stageProdRenamed a cc h δ G n) ∈
        weightAtMost p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) (γ n) := by
    intro n h1 hn
    have hdn := stageProd_totalDegree G (fun i => (hh i).2.1) (fun i => (hh i).2.2) hn
    have hmono := specializationWeightBound_mono d kBound G hn
    obtain ⟨-, -, hγ⟩ := hst n h1 hn
    constructor
    · have hb := liftForm_mem_weightAtMost_of_totalDegree (p := p) (m := m) (stageProdRenamed a cc h δ G n)
        ((totalDegree_rename_le _ _).trans (hdn.trans hmono))
      refine weightAtMost_mono' (mul_mem_weightAtMost hY1 hb) ?_
      exact_mod_cast (show kY + specializationWeightBound d kBound G (d + 1) ≤ k by omega)
    · have hb := liftForm_rename_mem_weightAtMost (p := p) (m := m) (ω := fun x : ι × Fin d => τ x.1)
        hmax (prodIdxMap a cc) hτle (stageProd h δ G n)
      refine weightAtMost_mono' (mul_mem_weightAtMost hYτ hb) (le_trans ?_ hγ)
      have hc : ((stageProd h δ G n).totalDegree : ℝ) ≤ specializationWeightBound d kBound G (n + 1) := by
        exact_mod_cast hdn
      linarith [mul_le_mul_of_nonneg_left hc hmax]
  refine nullFiltration_chain (rr := r) (τ := fun x : ι × Fin d => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, liftForm p (fun _ : ι × Fin d => m + 1) K (X (slotIdx j, i))) ^ g j)
    (kStep := kStep) (fun n => Y * liftForm p _ K (stageProdRenamed a cc h δ G n)) hd hk ?_ ?_ hBounds
  · show Y * liftForm p _ K (stageProdRenamed a cc h δ G 0) ∈ _
    rw [stageProdRenamed_zero]
    exact hInit
  · intro j hj _
    obtain ⟨hslot, hg, -⟩ := hst (j + 1) (by omega) (by omega)
    obtain ⟨A, B, Cpoly, dA, dB, dC, hid⟩ := step_ideal_identity a cc s₀ t₀ G M₀ hh hj
    have hg' : g (j + 1) = G (j + 2) := hg
    have hA1 : (d - 1) * G (j + 2) ≤ specializationWeightBound d kBound G (j + 2) := by
      show _ ≤ specializationWeightBound d kBound G (j + 1) + kBound + (d - 1) * G (j + 2)
      omega
    have hA : (d - 1) * G (j + 2) ≤ specializationWeightBound d kBound G (d + 1) :=
      hA1.trans (specializationWeightBound_mono d kBound G (show j + 1 ≤ d by omega))
    have hSpecLe : specializationWeightBound d kBound G (j + 1) ≤
        specializationWeightBound d kBound G (d + 1) :=
      specializationWeightBound_mono d kBound G hj.le
    have hG : G (j + 2) ≤ specializationWeightBound d kBound G (d + 1) + G (d + 1) := by
      by_cases h1 : d = 1
      · have : j + 2 = d + 1 := by omega
        rw [this]
        omega
      · have : G (j + 2) ≤ (d - 1) * G (j + 2) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hb : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → N ≤ kStep →
        liftForm p (fun _ : ι × Fin d => m + 1) K f ∈
          weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 (kStep : ℝ) :=
      fun f N hf hN => liftForm_mem_weightAtMost_of_totalDegree f (hf.trans hN)
    have hYb : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → kY + N ≤ kStep →
        Y * liftForm p (fun _ : ι × Fin d => m + 1) K f ∈
          weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 (kStep : ℝ) :=
      fun f N hf hN => weightAtMost_mono'
        (mul_mem_weightAtMost hY1 (liftForm_mem_weightAtMost_of_totalDegree f hf))
        (by exact_mod_cast hN)
    have hc : M₀ ^ G (j + 2) ≠ 0 := pow_ne_zero _ hM
    show Y * liftForm p _ K (stageProdRenamed a cc h δ G (j + 1)) ∈ (Submodule.span K
        {(∏ i, liftForm p (fun _ : ι × Fin d => m + 1) K (X (slotIdx (j + 1), i))) ^ g (j + 1)} ⊔
          relationSpace p K (m + 1) k r ⊔
        Submodule.span K {Y * liftForm p _ K (stageProdRenamed a cc h δ G j)}) *
          weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 (kStep : ℝ)
    rw [hslot, hg']
    refine (Submodule.smul_mem_iff _ hc).1 ?_
    have hLift := congrArg (liftForm p (fun _ : ι × Fin d => m + 1) K) hid
    simp only [map_add, map_mul, map_pow, map_prod, liftForm_C] at hLift
    have key : (M₀ ^ G (j + 2)) • (Y * liftForm p _ K (stageProdRenamed a cc h δ G (j + 1))) =
        Y * liftForm p _ K (stageProdRenamed a cc h δ G j) * liftForm p _ K A +
        (∏ i, liftForm p (fun _ : ι × Fin d => m + 1) K (X (cc, i))) ^ G (j + 2) *
          (Y * liftForm p _ K B) +
        liftForm p _ K (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M₀) *
          (Y * liftForm p _ K Cpoly) := by
      rw [Algebra.smul_def, map_pow]
      linear_combination Y * hLift
    rw [key]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (hb A _ dA (by omega))
    · exact Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (hYb B _ dB (by omega))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_right (hrel _)))
        (hYb Cpoly _ dC (by omega))

-- Project 11 · P.M20152 · lines 452–460
theorem multivariateSpecializationSpec : MultivariateSpecializationSpec := by
  intro p _ ι κ _ _ _ d m k kStep kBound kY r slotIdx τ γ g G a cc s₀ t₀ M₀ Y γY h δ hd _ hM hτ hst
    hkStep hk hrel hh hY1 hYτ hInit
  have : CharP (PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeFieldClosure p)).injective p
  have hM' : ((M₀ : ℤ) : PrimeFieldClosure p) ≠ 0 := fun e =>
    hM ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p M₀).1 e)
  exact multivariateSpecialization_aux hd hM' hτ hst hkStep hk hrel hh hY1 hYτ hInit

end EffectiveSubspaceReading
