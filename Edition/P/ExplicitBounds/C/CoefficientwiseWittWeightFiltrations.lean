/- Reading edition
Constructs coefficientwise filtrations controlling index weights, total weights and
evaluated relation products, and combines compatible index and total bounds to obtain
relation filtration membership.
-/

import P.ExplicitBounds.W.WittWeightsAndTruncatedTaylorOperators
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
import P.CoordinateModels.W.WittAdditionPullbackVariables

open scoped BigOperators
noncomputable section

namespace ArithBounds.WittRegularity

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section PolynomialVariables
variable {S σ : Type} [CommRing S]

theorem pow_mem_filtration3 (Φ : WittAuxiliary.Filtration2 S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem prod_pow_mem_filtration (Φ : WittAuxiliary.Filtration2 S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact Φ.mul (pow_mem_filtration3 Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem has_witt_degree_bound_prod_pow {Φ : WittAuxiliary.Filtration2 S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ)
    {γ : ℤ} (h : ∀ v ∈ s, WittAuxiliary.HasWittDegreeBound Φ γ m (z v)) :
    WittAuxiliary.HasWittDegreeBound Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WittAuxiliary.HasWittDegreeBound.one2 : WittAuxiliary.HasWittDegreeBound Φ 0 m (1 : WittVector p S))
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).of_eq2 (by push_cast; ring)

end PolynomialVariables

section WittEvaluation2
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def coeffWeightGroup (M : ℝ → Submodule K A) : AddSubgroup (CoordPolynomial A dep) where
  carrier := {P | ∀ J, P.coeff J ∈ M (indexWeight p 1 J)}
  add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J)

variable {p}

theorem mem_coeff_weight_group_iff {M : ℝ → Submodule K A} {P : CoordPolynomial A dep} :
    P ∈ coeffWeightGroup p M ↔ ∀ J, P.coeff J ∈ M (indexWeight p 1 J) := Iff.rfl

variable (p dep)

def coeffWeightFiltration2 (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : WittAuxiliary.Filtration2 (CoordPolynomial A dep) where
  F γ := coeffWeightGroup p (M γ)
  one := mem_coeff_weight_group_iff.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, index_weight_zero2]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := mem_coeff_weight_group_iff.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have hWeightSum : indexWeight p 1 x.1 + indexWeight p 1 x.2 = indexWeight p 1 J := by
      rw [← index_weight_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (mem_coeff_weight_group_iff.1 ha x.1) (mem_coeff_weight_group_iff.1 hb x.2))
    rwa [hWeightSum] at this

end WittEvaluation2

section coordinateTransport
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def weightScale : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem weight_scale_nonneg : 0 ≤ weightScale p n := by
  unfold weightScale; positivity

theorem coord_weight_eq_pow_mul_weight_scale (v : CoordIndex fun _ : ι => n) : coordWeight p v = (p : ℝ) ^ v.1.2 * weightScale p n := by
  simp only [coordWeight, weightScale]; ring

variable (p K n ι) in
def weightThresholdSpace (γ : ℤ) (s : ℝ) : Submodule K (Construction6.TruncWittPoly K n ι) := if (γ : ℝ) * weightScale p n
    ≤ s then ⊤ else ⊥

theorem mem_weight_threshold_space_of_le {γ : ℤ} {s : ℝ} {x : Construction6.TruncWittPoly K n ι} (h : (γ : ℝ) * weightScale
    p n ≤ s) :
    x ∈ weightThresholdSpace p K n ι γ s := by
  simp [weightThresholdSpace, h]

theorem eq_zero_of_mem_below_weight_threshold {γ : ℤ} {s : ℝ} {x : Construction6.TruncWittPoly K n ι} (hx : x ∈ weightThresholdSpace
    p K n ι γ s)
    (h : ¬ (γ : ℝ) * weightScale p n ≤ s) : x = 0 := by
  simpa [weightThresholdSpace, h] using hx

variable (p K n ι) in
def lowerWeightFiltration : WittAuxiliary.Filtration2 (CoordPolynomial (Construction6.TruncWittPoly K n ι) fun _ : ι => n) :=
  coeffWeightFiltration2 p _ (weightThresholdSpace p K n ι) (mem_weight_threshold_space_of_le (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * weightScale p n ≤ s
    · by_cases h2 : (δ : ℝ) * weightScale p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * weightScale p n ≤ s + t := by linarith
        simp [weightThresholdSpace, h1, h2, h3]
      · simp [weightThresholdSpace, h2]
    · simp [weightThresholdSpace, h1]

theorem mem_lower_weight_filtration_iff {γ : ℤ} {P : CoordPolynomial (Construction6.TruncWittPoly K n ι) fun _ : ι => n} :
    P ∈ (lowerWeightFiltration p K n ι).F γ ↔ ∀ J, P.coeff J ∈ weightThresholdSpace p K n ι γ (indexWeight p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def totalWeightFiltration : WittAuxiliary.Filtration2 (CoordPolynomial (Construction6.TruncWittPoly K n ι) fun _ : ι => n) :=
  coeffWeightFiltration2 p _ (fun γ s => weightAtMost p (fun _ : ι => n) K 1 (γ * weightScale p n - s)) (one_mem_weight_at_most (by simp))
    fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * weightScale p n - (s + t) =
          (γ * weightScale p n - s) + (δ * weightScale p n - t) := by
        push_cast; ring
      change x * y ∈ weightAtMost p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * weightScale p n - (s + t))
      rw [e]; exact mul_mem_weightAtMost hx hy

theorem mem_total_weight_filtration_iff {γ : ℤ} {P : CoordPolynomial (Construction6.TruncWittPoly K n ι) fun _ : ι => n} :
    P ∈ (totalWeightFiltration p K n ι).F γ ↔
      ∀ J, P.coeff J ∈ weightAtMost p (fun _ : ι => n) K 1 (γ * weightScale p n - indexWeight p 1 J) := Iff.rfl

theorem total_weight_filtration_monotone : Monotone (totalWeightFiltration p K n ι).F := by
  intro γ δ h P hP
  refine mem_total_weight_filtration_iff.2 fun J => weight_at_most_mono6 ?_ (mem_total_weight_filtration_iff.1 hP J)
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  nlinarith [weight_scale_nonneg (p := p) (n := n)]

variable (K) in
def evalWeightInterval (r : CoordinateFamily p κ (Construction6.TruncWittPoly K n ι)) (lo hi e : ℝ) : Submodule K
    (Construction6.TruncWittPoly K n ι) :=
  (weightAtLeast p (fun _ : κ => n) K 1 lo ⊓ weightAtMost p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    weightAtMost p (fun _ : ι => n) K 1 e

variable {r : CoordinateFamily p κ (Construction6.TruncWittPoly K n ι)}

private theorem weight_at_most_mul_le {dep : ι → ℕ} {a b : ℝ} :
    weightAtMost p dep K 1 a * weightAtMost p dep K 1 b ≤ weightAtMost p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weightAtMost hx hy

theorem eval_weight_interval_mul_le {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : evalWeightInterval K r lo₁ hi₁ e₁ * evalWeightInterval K r lo₂ hi₂ e₂ ≤ evalWeightInterval K r lo hi e := by
  subst hl hh he
  have hw : (weightAtLeast p (fun _ : κ => n) K 1 lo₁ ⊓ weightAtMost p (fun _ : κ => n) K 1 hi₁).map
        (ev K (fun _ : κ => n) r).toLinearMap *
      (weightAtLeast p (fun _ : κ => n) K 1 lo₂ ⊓ weightAtMost p (fun _ : κ => n) K 1 hi₂).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (weightAtLeast p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ weightAtMost p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    rw [← Submodule.map_mul]
    exact Submodule.map_mono <|
      Submodule.mul_le.2 fun a ha b hb => ⟨mul_mem_weight_ge ha.1 hb.1, mul_mem_weightAtMost ha.2 hb.2⟩
  unfold evalWeightInterval
  rw [mul_mul_mul_comm]
  exact mul_le_mul' hw weight_at_most_mul_le

theorem eval_weight_interval_mono {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    evalWeightInterval K r lo hi e ≤ evalWeightInterval K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (weight_at_least_antitone hl) (weight_at_most_mono6 hh)) hx) (weight_at_most_mono6 he hy)

theorem mul_mem_eval_weight_interval {lo hi e e' : ℝ} {x y : Construction6.TruncWittPoly K n ι} (hx : x ∈ evalWeightInterval K r
    lo hi e)
    (hy : y ∈ weightAtMost p (fun _ : ι => n) K 1 e') : x * y ∈ evalWeightInterval K r lo hi (e + e') := by
  have h : evalWeightInterval K r lo hi e * weightAtMost p (fun _ : ι => n) K 1 e' ≤ evalWeightInterval K r lo hi (e + e') := by
    unfold evalWeightInterval
    rw [mul_assoc]
    exact mul_le_mul' le_rfl weight_at_most_mul_le
  exact h (Submodule.mul_mem_mul hx hy)

theorem mem_eval_weight_interval_of_mem_weight {lo hi e : ℝ} {x : Construction6.TruncWittPoly K n ι} (hl : lo ≤ 0) (hh : 0 ≤
    hi)
    (hx : x ∈ weightAtMost p (fun _ : ι => n) K 1 e) : x ∈ evalWeightInterval K r lo hi e := by
  rw [← one_mul x]
  exact Submodule.mul_mem_mul ⟨1, ⟨one_mem_weight_at_least hl, one_mem_weight_at_most hh⟩, by simp⟩ hx

variable (K r) in
def evalFiltration (c : ℝ) : WittAuxiliary.Filtration2 (CoordPolynomial (Construction6.TruncWittPoly K n ι) fun _ : ι => n) :=
  coeffWeightFiltration2 p _
    (fun γ s => evalWeightInterval K r (γ * weightScale p n - s) (γ * weightScale p n) (c * (γ * weightScale p n) - s))
    (mem_eval_weight_interval_of_mem_weight (by simp) (by simp) (one_mem_weight_at_most (by simp))) fun γ δ s t =>
      eval_weight_interval_mul_le (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem mem_eval_filtration_iff {c : ℝ} {γ : ℤ} {P : CoordPolynomial (Construction6.TruncWittPoly K n ι) fun _ : ι => n} :
    P ∈ (evalFiltration K r c).F γ ↔ ∀ J, P.coeff J ∈
      evalWeightInterval K r (γ * weightScale p n - indexWeight p 1 J) (γ * weightScale p n)
        (c * (γ * weightScale p n) - indexWeight p 1 J) := Iff.rfl

theorem mem_eval_filtration_of_lower_and_total {c : ℝ} {γ δ : ℤ} {P : CoordPolynomial (Construction6.TruncWittPoly K n ι) fun _ : ι => n}
    (hI : P ∈ (lowerWeightFiltration p K n ι).F γ) (hT : P ∈ (totalWeightFiltration p K n ι).F δ) (hδ : (δ : ℝ) = c * γ)
    (hγ : 0 ≤ γ) : P ∈ (evalFiltration K r c).F γ := by
  refine mem_eval_filtration_iff.2 fun J => ?_
  by_cases h : (γ : ℝ) * weightScale p n ≤ indexWeight p 1 J
  · refine mem_eval_weight_interval_of_mem_weight (by linarith) (mul_nonneg (by exact_mod_cast hγ) weight_scale_nonneg) ?_
    have := mem_total_weight_filtration_iff.1 hT J
    rwa [hδ, mul_assoc] at this
  · rw [eq_zero_of_mem_below_weight_threshold (mem_lower_weight_filtration_iff.1 hI J) h]
    exact zero_mem _

end coordinateTransport

end ArithBounds.WittRegularity
