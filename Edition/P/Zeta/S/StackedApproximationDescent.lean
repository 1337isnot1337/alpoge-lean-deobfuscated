/- Reading edition
Shows that fixedness passes along a determining relation, and that an approximation bound
for κ stacked copies of two families yields an approximation of the originals with error
divided by √κ.
-/

module
public import P.Zeta.A.ActionCloseness
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
public import P.ZeroEstimates.N.NondegenerateSequenceExtension
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace

variable {w : ZeroEstimates.Setup2} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem fixed_of_determinedBy {Θ Λ : Type} {Y : SampleDomain → Θ} {Z : SampleDomain → Λ} (h : determinedBy Y Z) {u : w.A.M.F}
    (hu : Invariant2 Y u) : Invariant2 Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem le_of_stack_le_div_sqrt (act : Γ → Δ → Γ) (ξ : StructuralData w Γ) (y : StructuralData w Δ) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ}
    (h : Le (fun (a : Fin κ → Γ) (d : Fin κ → Δ) k => act (a k) (d k)) (StructuralData.stack fun _ : Fin κ => ξ)
      (StructuralData.stack fun _ : Fin κ => y) δ) :
    Le act ξ y (δ / √κ) := by
  classical
  have zeroIdx : Fin κ := ⟨0, hκ⟩
  have hb : ∀ d, Function.Bijective fun a => act a d := by
    intro d₀
    have hStackBij := h.1 (fun _ => d₀)
    constructor
    · intro a b hab
      have e : (fun _ : Fin κ => a) = fun _ => b :=
        hStackBij.1 (funext fun _ => hab)
      exact congrFun e zeroIdx
    · intro c
      obtain ⟨a, ha⟩ := hStackBij.2 (fun _ => c)
      exact ⟨a zeroIdx, congrFun ha zeroIdx⟩
  refine ⟨hb, fun A X hAX => ?_⟩
  set act' : Γ × Δ → Γ × Δ := fun p => (act p.1 p.2, p.2) with hActBound
  have hb' : Function.Bijective act' := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ e
      simp only [hActBound, Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      exact Prod.ext ((hb d).1 e1) rfl
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp [hActBound, ha]⟩
  have hBalancedAct : isBalancedMap act' := uniform_fibers_equiv (Equiv.ofBijective act' hb')
  obtain ⟨elem⟩ : Nonempty SampleDomain := inferInstance
  have : Nonempty (Γ × Δ) := ⟨(A elem, X elem)⟩
  obtain ⟨trueTags, -, hTags⟩ := ZeroEstimates.Cone.Helpers5.exists_nondegenerate_sequence_from hAX
  have hU : Uniform2 fun ω (k : Fin κ) => trueTags k ω := hTags (Fin κ) Fin.valEmbedding
  obtain ⟨witnessSet, hWitness2⟩ := (nondegenerate_family_iff (E := fun k : Fin κ => trueTags k)).1 hU
  set f₁ : (SampleDomain → Γ × Δ) → w.A.M.F := fun E => (StructuralData.box ξ y).Y E
  set f₂ : (SampleDomain → Γ × Δ) → w.A.M.F := fun E => (StructuralData.box ξ y).Y (act' ∘ E)
  have hEqvFirst : Eqv f₁ := (StructuralData.box ξ y).eqv
  have hEqvSecond : Eqv f₂ := Eqv.comp (StructuralData.box ξ y).eqv hBalancedAct
  have hconst : ∀ E : SampleDomain → Γ × Δ, Uniform2 E →
      dist (f₁ E) (f₂ E) ^ 2 = dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o)) ^ 2 := by
    intro E hE
    rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, ← inner_self, ← inner_self,
      Eqv.inner_eq_integral_mul hEqvFirst hEqvFirst hAX hE, Eqv.inner_eq_integral_mul hEqvSecond hEqvSecond hAX hE, Eqv.inner_eq_integral_mul hEqvFirst hEqvSecond hAX hE]
  have hfst : ∀ k : Fin κ, Invariant2 (trueTags k) (ξ.Y fun o => (trueTags k o).1) := fun k =>
    fixed_of_determinedBy (fun ω ω' e => by rw [e]) (ξ.fix _ (Uniform2.toPaired (witnessSet k)))
  have hsnd : ∀ k : Fin κ, Invariant2 (trueTags k) (y.Y fun o => (trueTags k o).2) := fun k =>
    fixed_of_determinedBy (fun ω ω' e => by rw [e]) (y.fix _ (Uniform2.snd (witnessSet k)))
  have hact : ∀ k : Fin κ, Invariant2 (trueTags k) (ξ.Y fun o => act (trueTags k o).1 (trueTags k o).2) := by
    intro k
    have hu : Uniform2 (act' ∘ trueTags k) := (witnessSet k).comp hBalancedAct
    refine fixed_of_determinedBy (Y := fun o => act (trueTags k o).1 (trueTags k o).2) (fun ω ω' e => by dsimp only; rw [e]) ?_
    exact ξ.fix _ (Uniform2.toPaired hu)
  have hx : ∀ k : Fin κ, (ξ.Y fun o => (trueTags k o).1) ∈ stabilizerSlice w.A (trueTags k) := fun k =>
    ⟨hfst k, ξ.mean _ (Uniform2.toPaired (witnessSet k))⟩
  have hx' : ∀ k : Fin κ, (y.Y fun o => (trueTags k o).2) ∈ stabilizerSlice w.A (trueTags k) := fun k =>
    ⟨hsnd k, y.mean _ (Uniform2.snd (witnessSet k))⟩
  have hx'' : ∀ k : Fin κ, (ξ.Y fun o => act (trueTags k o).1 (trueTags k o).2) ∈ stabilizerSlice w.A (trueTags k) := fun k =>
    ⟨hact k, ξ.mean _ (Uniform2.toPaired ((witnessSet k).comp hBalancedAct))⟩
  have hu : ∀ k : Fin κ, f₁ (trueTags k) ∈ stabilizerSlice w.A (trueTags k) := fun k =>
    ⟨(StructuralData.box ξ y).fix _ (witnessSet k), (StructuralData.box ξ y).mean _ (witnessSet k)⟩
  have hF2Mem : ∀ k : Fin κ, f₂ (trueTags k) ∈ stabilizerSlice w.A (trueTags k) := fun k =>
    ⟨fixed_of_determinedBy (Y := act' ∘ trueTags k) (fun ω ω' e => by simp only [Function.comp, e])
      ((StructuralData.box ξ y).fix _ ((witnessSet k).comp hBalancedAct)), (StructuralData.box ξ y).mean _ ((witnessSet k).comp hBalancedAct)⟩
  obtain ⟨-, hr1⟩ := ZeroEstimates.dist_sq_and_box_sum_of_mutually_indep w.A hWitness2 hx hx'
  obtain ⟨-, hActBoxSum⟩ := ZeroEstimates.dist_sq_and_box_sum_of_mutually_indep w.A hWitness2 hx'' hx'
  obtain ⟨hd, -⟩ := ZeroEstimates.dist_sq_and_box_sum_of_mutually_indep w.A hWitness2 hu hF2Mem
  have hNondegPair : Uniform2 fun o => ((fun k : Fin κ => (trueTags k o).1), (fun k : Fin κ => (trueTags k o).2)) :=
    hU.comp (uniform_fibers_equiv (Equiv.arrowProdEquivProdArrow _ _ _))
  have hP := h.2 _ _ hNondegPair
  have hP' : dist (coneSum Finset.univ fun k : Fin κ => f₁ (trueTags k))
      (coneSum Finset.univ fun k : Fin κ => f₂ (trueTags k)) ≤ δ := by
    have e1 : coneSum Finset.univ (fun k : Fin κ => f₁ (trueTags k)) =
        coneSum Finset.univ (fun k : Fin κ => ξ.Y fun o => (trueTags k o).1) ⊞₂
          coneSum Finset.univ (fun k : Fin κ => y.Y fun o => (trueTags k o).2) := hr1.symm
    have e2 : coneSum Finset.univ (fun k : Fin κ => f₂ (trueTags k)) =
        coneSum Finset.univ (fun k : Fin κ => ξ.Y fun o => act (trueTags k o).1 (trueTags k o).2) ⊞₂
          coneSum Finset.univ (fun k : Fin κ => y.Y fun o => (trueTags k o).2) := hActBoxSum.symm
    rw [e1, e2]
    exact hP
  set D := dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o))
  have hsum : dist (coneSum Finset.univ fun k : Fin κ => f₁ (trueTags k))
      (coneSum Finset.univ fun k : Fin κ => f₂ (trueTags k)) ^ 2 = κ * D ^ 2 := by
    rw [hd, Finset.sum_congr rfl fun (k : Fin κ) _ => hconst (trueTags k) (witnessSet k), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDeltaNonneg : 0 ≤ δ := dist_nonneg.trans hP'
  have hsq : (κ : ℝ) * D ^ 2 ≤ δ ^ 2 := by
    rw [← hsum]
    exact pow_le_pow_left₀ dist_nonneg hP' 2
  have hKappaPos : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hs0 : 0 < √(κ : ℝ) := Real.sqrt_pos.2 hKappaPos
  have hD0 : 0 ≤ D := dist_nonneg
  have hDSqrtLe : D * √(κ : ℝ) ≤ δ := by
    refine (pow_le_pow_iff_left₀ (by positivity) hDeltaNonneg two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hKappaPos.le, mul_comm]
    exact hsq
  show D ≤ δ / √(κ : ℝ)
  rw [le_div_iff₀ hs0]
  exact hDSqrtLe

end ZetaTheory.Full2
