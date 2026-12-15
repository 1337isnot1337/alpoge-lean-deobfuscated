/- Reading edition
Lifts direction vectors into pairs with an extra coordinate, shows the lifts of an
invertible matrix plus the unit pair form a basis, and deduces tagged families span the
whole space.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields
open scoped NNReal Classical Matrix

namespace TaggedSpanAndBasis

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r : ℕ}

theorem up_zero : up K (0 : Fin r → Ω) = 0 := by
  ext <;> simp [up]

theorem up_add (a c : Fin r → Ω) : up K (a + c) = up K a + up K c := by
  ext <;> simp [up]

theorem up_smul (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

def augmentedRows (ε : Matrix (Fin r) (Fin r) Ω) : Fin (r + 1) → SubFamily K r :=
  Fin.lastCases (0, 1) fun i => up K (ε i)

theorem linearIndependent_extendedDirections (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    LinearIndependent K (augmentedRows (K := K) ε) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [augmentedRows, Fin.lastCases_castSucc, Fin.lastCases_last] at hg
  have h2 := congrArg Prod.snd hg
  simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, up, mul_zero, Finset.sum_const_zero, zero_add,
    Prod.snd_zero, smul_eq_mul, mul_one] at h2
  have h1 := congrArg Prod.fst hg
  simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, h2, zero_smul, add_zero] at h1
  have hWitness : (fun i : Fin r => g i.castSucc) ᵥ* ε.map (algebraMap Ω K) = 0 := by
    ext j
    have := congrFun h1 j
    simpa [up, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
  have hDetNeZero : (ε.map (algebraMap Ω K)).det ≠ 0 := by
    rw [show (ε.map (algebraMap Ω K)).det = algebraMap Ω K ε.det from (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).2 hε
  have hz : (fun i : Fin r => g i.castSucc) = 0 := by
    by_contra hNonzero
    exact hDetNeZero (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, hNonzero, hWitness⟩)
  intro i
  induction i using Fin.lastCases with
  | last => exact h2
  | cast i => exact congrFun hz i

theorem card_fin_succ_eq_finrank_pair : Fintype.card (Fin (r + 1)) = finrank K (SubFamily K r) := by
  simp [Module.finrank_prod]

theorem exists_basis_extending_rows (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    ∃ e : Basis (Fin (r + 1)) K (SubFamily K r), basisExtendsRows ε e := by
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (linearIndependent_extendedDirections ε hε) card_fin_succ_eq_finrank_pair, ?_, ?_⟩
  · intro i
    simp [augmentedRows]
  · simp [augmentedRows]

theorem up_mem_of_mem_span {M : Submodule K (SubFamily K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M) {v : Fin r → Ω}
    (hWitness : v ∈ Submodule.span Ω E) : up K v ∈ M := by
  induction hWitness using Submodule.span_induction with
  | mem e he => exact hE e he
  | zero => rw [up_zero]; exact M.zero_mem
  | add a c _ _ ha hc => rw [up_add]; exact M.add_mem ha hc
  | smul c a _ ha => rw [up_smul]; exact M.smul_mem _ ha

theorem eq_top_of_lift_span {M : Submodule K (SubFamily K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M)
    (hSpanTop20 : Submodule.span Ω E = ⊤) (w : Fin r → K) {σ : K} (hσ : σ ≠ 0) (hw : ((w, σ) : SubFamily K r) ∈ M) :
    M = ⊤ := by
  have hbase : ∀ v : Fin r → K, ((v, 0) : SubFamily K r) ∈ M := by
    intro v
    have hWitness : ((v, 0) : SubFamily K r) = ∑ j, v j • up K (Pi.single j (1 : Ω)) := by
      ext i
      · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [up, Prod.snd_sum]
    rw [hWitness]
    exact M.sum_mem fun j _ => M.smul_mem _ (up_mem_of_mem_span E hE (hSpanTop20 ▸ Submodule.mem_top))
  rw [eq_top_iff]
  rintro ⟨v, c⟩ -
  have hvc : ((v, c) : SubFamily K r) = (c / σ) • ((w, σ) : SubFamily K r) + ((v - (c / σ) • w, 0) : SubFamily K r) := by
    ext i
    · simp
    · simp [div_mul_cancel₀ _ hσ]
  rw [hvc]
  exact M.add_mem (M.smul_mem _ hw) (hbase _)

theorem span_generators_eq_top {L : Type} [Field L] [Algebra L Ω] {t : Ω} {x : K} (k : GaloisBasis) (hClosure32 : LocalDivisorGeneratorLaws) (hL : FunctionFieldBase L t)
    (hx : FunctionFieldBase Ω x) {A A' : Derivation ℤ K K} {κ : Fin r → Ω} {ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0}
    {P : Finset (Fin r → Ω)} {G : Finset (SubFamily K r)} {D baseVec2 orthVec : RationalDivisor K} (hS : LogarithmicGeneratorData A A' κ ν P G D baseVec2 orthVec) :
    Submodule.span K (G : Set (SubFamily K r)) = ⊤ := by
  have := hx.closed
  obtain ⟨b⟩ := k.nonempty_scaled_point hL
  obtain ⟨u, θ, y, hu, hθ, hy, -, p, -, -, w, hG⟩ := hS.shape b ⊤ fun _ _ => ValuationSubring.mem_top _
  have hu0 := ((hClosure32 K ⊤).2.1 D u hu).1
  have hThetaMem := ((hClosure32 K ⊤).2.1 baseVec2 θ hθ).1
  have hy0 := ((hClosure32 K ⊤).2.1 (-orthVec) y hy).1
  set M := Submodule.span K (G : Set (SubFamily K r))
  have key : ∀ s, s ∈ Submodule.span (⊤ : ValuationSubring K) (G : Set (SubFamily K r)) → s ∈ M := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => exact M.zero_mem
    | add a c _ _ ha hc => exact M.add_mem ha hc
    | smul c a _ ha => exact M.smul_mem (c : K) ha
  have gen : ∀ s, s ∈ (fun e => u • up K e) '' {v | ν b v ≤ 1} ∪ {(u / y) • up K p, (w, u * θ * y)} → s ∈ M :=
    fun s hs => key s (hG ▸ Submodule.subset_span hs)
  have hE : ∀ e ∈ {v | ν b v ≤ 1}, up K e ∈ M := by
    intro e he
    have h1 := gen _ (Set.mem_union_left _ (Set.mem_image_of_mem _ he))
    have h2 := M.smul_mem u⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at h2
  obtain ⟨n, e, he, hbSpec⟩ := hS.degreeSub.1 b
  have hSpanTop20 : Submodule.span Ω {v | ν b v ≤ 1} = ⊤ := by
    rw [eq_top_iff, ← he]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    have hi := hbSpec (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    show ν b (e i) ≤ 1
    rw [hi]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = i <;> simp [hj]
  exact eq_top_of_lift_span _ hE hSpanTop20 w (mul_ne_zero (mul_ne_zero hu0 hThetaMem) hy0)
    (gen _ (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl)))

end TaggedSpanAndBasis

theorem tagged_basis_proof : TaggedBasisStep := by
  intro k hReindex5 hClosure32 L Ω K _ _ _ _ _ t x hL hx A A' _hA r κ ν P G D baseVec2 orthVec hS
  exact ⟨TaggedSpanAndBasis.span_generators_eq_top k hClosure32 hL hx hS, fun ε hε => TaggedSpanAndBasis.exists_basis_extending_rows ε hε⟩
