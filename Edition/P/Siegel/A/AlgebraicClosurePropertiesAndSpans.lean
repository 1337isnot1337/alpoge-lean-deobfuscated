/- Reading edition
Develops closure of function predicates under constants, sums and products, extends it to
determinants, adjugates and matrix-vector products, then uses a maximal linearly
independent subfamily spanning all vectors to prove a stated implication.
-/

import Mathlib
import P.Siegel.L.LieAlgebraBoundAssembly

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

section Closure

variable {E : Type}

private def IsRingClosed (Q : (E → ℂ) → Prop) : Prop :=
  (∀ c : ℂ, Q fun _ => c) ∧ (∀ f g, Q f → Q g → Q fun w => f w + g w) ∧
    ∀ f g, Q f → Q g → Q fun w => f w * g w

private theorem IsRingClosed.sub2 {Q : (E → ℂ) → Prop} (hQ : IsRingClosed Q) {f g : E → ℂ}
    (hf : Q f) (hg : Q g) : Q fun w => f w - g w := by
  have h := hQ.2.1 _ _ hf (hQ.2.2 _ _ (hQ.1 (-1)) hg)
  simpa [sub_eq_add_neg] using h

private theorem IsRingClosed.sum_closed {Q : (E → ℂ) → Prop} (hQ : IsRingClosed Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∑ i ∈ s, f i w := by
  have h := Finset.sum_induction (s := s) f Q (fun a b ha hb => hQ.2.1 a b ha hb) (hQ.1 0)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.sum_apply]

private theorem IsRingClosed.prod_closed {Q : (E → ℂ) → Prop} (hQ : IsRingClosed Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∏ i ∈ s, f i w := by
  have h := Finset.prod_induction (s := s) f Q (fun a b ha hb => hQ.2.2 a b ha hb) (hQ.1 1)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.prod_apply]

private theorem IsRingClosed.det {Q : (E → ℂ) → Prop} (hQ : IsRingClosed Q) {m : Type} [Fintype m]
    [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j) :
    Q fun w => (A w).det := by
  simp_rw [Matrix.det_apply']
  exact hQ.sum_closed Finset.univ
    (fun (σ : Equiv.Perm m) w => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A w (σ i) i)
    fun σ => hQ.2.2 _ _ (hQ.1 _) (hQ.prod_closed Finset.univ (fun i w => A w (σ i) i) fun i => hA _ _)

private theorem IsRingClosed.adjugate_entry_closed {Q : (E → ℂ) → Prop} (hQ : IsRingClosed Q) {m : Type}
    [Fintype m] [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (i j : m) : Q fun w => (A w).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine hQ.det (fun w => (A w).updateRow j (Pi.single i 1)) fun r c => ?_
  by_cases h : r = j
  · subst h
    simpa using hQ.1 ((Pi.single i (1 : ℂ) : m → ℂ) c)
  · simpa [Matrix.updateRow_ne h] using hA r c

private theorem IsRingClosed.mulVec_apply {Q : (E → ℂ) → Prop} (hQ : IsRingClosed Q) {m k : Type}
    [Fintype k] (A : E → Matrix m k ℂ) (v : E → k → ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (hWitness : ∀ j, Q fun w => v w j) (l : m) : Q fun w => (A w *ᵥ v w) l := by
  simp only [Matrix.mulVec, dotProduct]
  exact hQ.sum_closed Finset.univ (fun j w => A w l j * v w j) fun j => hQ.2.2 _ _ (hA l j) (hWitness j)

private theorem linearMap_apply_eq_sum_single2 {n ι : Type} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (X : Matrix n n ℂ) (l : ι) :
    P X l = ∑ p, ∑ q, X p q * P (Matrix.single p q 1) l := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hs : Matrix.single p q (X p q) = X p q • Matrix.single p q (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]

private theorem IsRingClosed.linearMap_apply_closed {Q : (E → ℂ) → Prop} (hQ : IsRingClosed Q) {n ι : Type}
    [Fintype n] [DecidableEq n] (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (A : E → Matrix n n ℂ)
    (hA : ∀ i j, Q fun w => A w i j) (l : ι) : Q fun w => P (A w) l := by
  have hExpand21 : (fun w => P (A w) l) = fun w => ∑ p, ∑ q, A w p q * P (Matrix.single p q 1) l :=
    funext fun w => linearMap_apply_eq_sum_single2 P (A w) l
  rw [hExpand21]
  exact hQ.sum_closed Finset.univ (fun p w => ∑ q, A w p q * P (Matrix.single p q 1) l) fun p =>
    hQ.sum_closed Finset.univ (fun q w => A w p q * P (Matrix.single p q 1) l) fun q =>
      hQ.2.2 _ _ (hA p q) (hQ.1 _)

end Closure

private theorem analyticAt_closure {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) : IsRingClosed fun f : E → ℂ => AnalyticAt ℂ f x :=
  ⟨fun _ => analyticAt_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem analyticOnNhd_closure {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) : IsRingClosed fun f : E → ℂ => AnalyticOnNhd ℂ f D :=
  ⟨fun _ => analyticOnNhd_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem closure_of_algebraic_input (n0 : hPos13) {d : Type} (D : Set (d → ℂ)) :
    IsRingClosed fun f : (d → ℂ) → ℂ => isAlgebraicFunction D f := by
  refine ⟨fun c => ?_, fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).1,
    fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).2⟩
  show isAlgebraicOver D id fun _ => c
  simpa using (n0 _ _ D id).2.1 (MvPolynomial.C c)

private theorem exists_max_linearIndependent {d V : Type} [Fintype d] [AddCommGroup V]
    [Module ℂ V] (v : ℂ → d → V) (Δ : Set ℂ) (hΔ : Δ.Nonempty) :
    ∃ hLeMul3 ∈ Δ, ∃ K : Finset d, LinearIndependent ℂ (fun k : K => v hLeMul3 k) ∧
      ∀ u ∈ Δ, ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v u k) → K'.card ≤ K.card := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ u ∈ Δ, ∃ K : Finset d, K.card = m ∧ LinearIndependent ℂ (fun k : K => v u k)
  obtain ⟨u0, hu0⟩ := hΔ
  have h0 : P 0 := ⟨u0, hu0, ∅, rfl, linearIndependent_empty_type⟩
  obtain ⟨hLeMul3, hu2, K, hK, hind⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card d)) h0
  exact ⟨hLeMul3, hu2, K, hind, fun u hu K' hK' =>
    hK ▸ Nat.le_findGreatest (Finset.card_le_univ K') ⟨u, hu, K', rfl, hK'⟩⟩

private theorem mem_span_of_maximal_independent {d V : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq d]
    (v : d → V) (K : Finset d) (hK : LinearIndependent ℂ fun k : K => v k)
    (hmax : ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v k) → K'.card ≤ K.card)
    (i : d) : v i ∈ Submodule.span ℂ (Set.range fun k : K => v k) := by
  by_contra h
  have hi : i ∉ K := fun hi => h (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hInsertIndep : LinearIndepOn ℂ v (insert i (K : Set d)) :=
    LinearIndepOn.insert hK (by rwa [Set.image_eq_range])
  rw [← Finset.coe_insert] at hInsertIndep
  have hle := hmax (insert i K) hInsertIndep
  rw [Finset.card_insert_of_notMem hi] at hle
  omega

theorem maximal_independent_reduction : localFrameFromInputs := by
  intro _ n0 n1 d n _ _ ω a Δ D hAlong hClosed13 hClosedStep
  classical
  obtain ⟨hLeMul3, hu2, K, hKIndep, hKMaximal⟩ :=
    exists_max_linearIndependent (fun u j => ω j (a u)) Δ hAlong.ne
  have haMem8 : a hLeMul3 ∈ D := hAlong.maps hu2
  let L := Fintype.linearCombination ℂ (fun k : K => ω k (a hLeMul3))
  have hKerBot : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext k
    exact Fintype.linearIndependent_iff.1 hKIndep c (by simpa [L, Fintype.linearCombination_apply] using hc) k
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective hKerBot
  have hPBasis : ∀ k : K, P (ω k (a hLeMul3)) = Pi.single k 1 := by
    intro k
    have h1 : L (Pi.single k 1) = ω k (a hLeMul3) := by
      simp [L, Fintype.linearCombination_apply_single]
    rw [← h1, ← LinearMap.comp_apply, hP, LinearMap.id_apply]
  obtain ⟨M, hM⟩ : ∃ M : (d → ℂ) → Matrix K K ℂ, ∀ w, M w = Matrix.of fun (l k : K) => P (ω k w) l :=
    ⟨_, fun _ => rfl⟩
  have hM1 : M (a hLeMul3) = 1 := by
    ext l k
    rw [hM, Matrix.of_apply, hPBasis, Pi.single_apply, Matrix.one_apply]
  have hPLinear : ∀ w (c : K → ℂ), P (∑ k, c k • ω k w) = M w *ᵥ c := by
    intro w c
    funext l
    simp [hM, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, mul_comm]
  have hindep : ∀ w, (M w).det ≠ 0 → LinearIndependent ℂ (fun k : K => ω k w) := by
    intro w hDetNe
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have hMulVecZero : M w *ᵥ c = 0 := by rw [← hPLinear, hc, map_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hDetNe hMulVecZero)
  obtain ⟨δ, hδ⟩ : ∃ δ : d → n → n → (d → ℂ) → ℂ, ∀ i p q w, δ i p q w =
      (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have closed : ∀ Q : ((d → ℂ) → ℂ) → Prop, IsRingClosed Q → (∀ j p q, Q fun w => ω j w p q) →
      Q (fun w => (M w).det) ∧ (∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k) ∧
        ∀ i p q, Q (δ i p q) := by
    intro Q hQ hQBase
    have hQEntries : ∀ l k, Q fun w => M w l k := by
      intro l k
      simp only [hM, Matrix.of_apply]
      exact hQ.linearMap_apply_closed P (ω k) (hQBase k) l
    have hadj : ∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k := fun i k =>
      hQ.mulVec_apply _ _ (hQ.adjugate_entry_closed M hQEntries) (fun l => hQ.linearMap_apply_closed P (ω i) (hQBase i) l) k
    refine ⟨hQ.det M hQEntries, hadj, fun i p q => ?_⟩
    have hExpand21 : δ i p q = fun w =>
        (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
      funext (hδ i p q)
    rw [hExpand21]
    exact hQ.sub2 (hQ.2.2 _ _ (hQ.det M hQEntries) (hQBase i p q))
      (hQ.sum_closed Finset.univ (fun k w => ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q) fun k =>
        hQ.2.2 _ _ (hadj i k) (hQBase k p q))
  have hClosedAt := closed _ (analyticAt_closure (a hLeMul3)) fun j p q => hClosed13 j p q (a hLeMul3) haMem8
  have hClosedD := closed _ (analyticOnNhd_closure D) fun j p q => hClosed13 j p q
  have hClosedStepD := closed _ (closure_of_algebraic_input n0 D) fun j p q => hClosedStep j p q
  have hDetNeZero : (M (a hLeMul3)).det ≠ 0 := by rw [hM1, Matrix.det_one]; exact one_ne_zero
  have hDetEventually : ∀ᶠ w in 𝓝 (a hLeMul3), (M w).det ≠ 0 := hClosedAt.1.continuousAt.eventually_ne hDetNeZero
  have hEventuallyZero3 : ∀ i p q, ∀ᶠ u in 𝓝 hLeMul3, a u ∈ D ∧ δ i p q (a u) = 0 := by
    intro i p q
    have hΔ : ∀ᶠ u in 𝓝 hLeMul3, u ∈ Δ := hAlong.isOpen.mem_nhds hu2
    have hDetNeNear : ∀ᶠ u in 𝓝 hLeMul3, (M (a u)).det ≠ 0 :=
      (hAlong.hAnalytic2 hLeMul3 hu2).continuousAt.tendsto.eventually hDetEventually
    filter_upwards [hΔ, hDetNeNear] with u hu hDetNe
    refine ⟨hAlong.maps hu, ?_⟩
    have hIndepAt := mem_span_of_maximal_independent (fun j => ω j (a u)) K (hindep _ hDetNe)
      (fun K' hK' => hKMaximal u hu K' hK') i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hIndepAt
    have hPi : P (ω i (a u)) = M (a u) *ᵥ c := by rw [← hc, hPLinear]
    have hadj : (M (a u)).adjugate *ᵥ P (ω i (a u)) = (M (a u)).det • c := by
      rw [hPi, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hentry : ω i (a u) p q = ∑ k, c k * ω k (a u) p q := by
      rw [← hc, Matrix.sum_apply]
      simp [Matrix.smul_apply]
    rw [hδ, hadj, hentry, Finset.mul_sum]
    simp [mul_assoc]
  have hDeltaZero : ∀ i p q, ∀ w ∈ D, δ i p q w = 0 := fun i p q =>
    (n1 d).1 D (δ i p q) a hLeMul3 hAlong.isOpenDomain hAlong.conv.isPreconnected (hClosedD.2.2 i p q)
      (hClosedStepD.2.2 i p q) (hAlong.ind hLeMul3 hu2) (hEventuallyZero3 i p q)
  refine ⟨hLeMul3, hu2, K, fun i k w => ((M w).det)⁻¹ * ((M w).adjugate *ᵥ P (ω i w)) k,
    fun i k => (hClosedAt.1.inv hDetNeZero).mul (hClosedAt.2.1 i k), ?_⟩
  filter_upwards [hDetEventually, hAlong.isOpenDomain.mem_nhds haMem8] with w hDetNe hwMem
  refine ⟨hindep w hDetNe, fun i => ?_⟩
  ext p q
  have h := hDeltaZero i p q w hwMem
  rw [hδ] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, eq_comm, inv_mul_eq_iff_eq_mul₀ hDetNe]
  linear_combination -h

end Siegel2.AnalyticUniformization
