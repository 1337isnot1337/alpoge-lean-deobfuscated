/- Reading edition
Shows that coordinatewise dependence preserves mutual independence and combines
independence within each pair with mutual independence across pairs to separate the two
coordinate families.
-/

module

public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Λ : σ → Type} [∀ α, Fintype (Λ α)] {T : ∀ α, SampleDomain → Λ α}

open Classical in
theorem mutually_indep_of_determined (hT : mutuallyIndep T) {Δ : σ → Type} {A : ∀ α, SampleDomain → Δ α}
    (hA : ∀ α, determinedBy (A α) (T α)) : mutuallyIndep A := by
  refine ⟨fun α => (hT.1 α).of_determined (hA α), fun c => ?_⟩
  let S : ∀ α, Finset (Λ α) := fun α => Finset.univ.filter fun v => ∃ ω, T α ω = v ∧ A α ω = c α
  have hS : ∀ α ω, A α ω = c α ↔ T α ω ∈ S α := by
    intro α ω
    constructor
    · intro h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ω, rfl, h⟩
    · intro h
      obtain ⟨ω', h1, h2⟩ := (Finset.mem_filter.1 h).2
      exact (hA α ω' ω h1).symm.trans h2
  have hloc : Loc fun ω α => T α ω := Loc.stack hT.1
  have e1 : prob (fun ω => ∀ α, A α ω = c α) = prob (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) := by
    refine prob_congr fun ω => ?_
    rw [Fintype.mem_piFinset]
    exact forall_congr' fun α => hS α ω
  have e2 : prob (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) =
      ∑ v ∈ Fintype.piFinset S, ∏ α, prob (fun ω => T α ω = v α) := by
    rw [prob_pred_eq_sum hloc (· ∈ Fintype.piFinset S) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hT.2 v]
    exact prob_congr fun ω => funext_iff
  have hExpEqPow2 : ∀ α, prob (fun ω => A α ω = c α) = ∑ u ∈ S α, prob (fun ω => T α ω = u) := by
    intro α
    rw [prob_congr fun ω => hS α ω]
    rw [prob_pred_eq_sum (hT.1 α) (· ∈ S α) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [e1, e2, Finset.prod_congr rfl fun α _ => hExpEqPow2 α, Finset.prod_univ_sum]

theorem indep_families_of_coordinatewise (hT : mutuallyIndep T) {Δ Δ' : σ → Type} {A : ∀ α, SampleDomain → Δ α} {B : ∀ α, SampleDomain → Δ' α}
    (hA : ∀ α, determinedBy (A α) (T α)) (hB : ∀ α, determinedBy (B α) (T α)) (hi : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  have hAB : ∀ α, determinedBy (pair2 (A α) (B α)) (T α) := fun α ω ω' h =>
    Prod.ext (hA α ω ω' h) (hB α ω ω' h)
  have iA := mutually_indep_of_determined hT hA
  have hBoxB := mutually_indep_of_determined hT hB
  have hBoxAB := mutually_indep_of_determined hT hAB
  refine ⟨Loc.stack iA.1, Loc.stack hBoxB.1, fun a b => ?_⟩
  have e1 : prob (fun ω => (fun α => A α ω) = a ∧ (fun α => B α ω) = b) =
      prob (fun ω => ∀ α, pair2 (A α) (B α) ω = (a α, b α)) := by
    refine prob_congr fun ω => ?_
    simp only [funext_iff, Prod.mk.injEq, pair2]
    exact forall_and.symm
  have e2 : prob (fun ω => (fun α => A α ω) = a) = prob (fun ω => ∀ α, A α ω = a α) :=
    prob_congr fun ω => funext_iff
  have hExpEqPow2 : prob (fun ω => (fun α => B α ω) = b) = prob (fun ω => ∀ α, B α ω = b α) :=
    prob_congr fun ω => funext_iff
  rw [e1, e2, hExpEqPow2, hBoxAB.2, iA.2, hBoxB.2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← (hi α).2.2]
  refine prob_congr fun ω => ?_
  simp only [pair2, Prod.mk.injEq]

theorem indep_projections_of_equiv {Λ₀ Λ₁ Λ₂ : Type} [Fintype Λ₀] [Fintype Λ₁] [Fintype Λ₂] {M : SampleDomain → Λ₀}
    (hM : Uniform2 M) (e : Λ₀ ≃ Λ₁ × Λ₂) : Indep (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2) := by
  have h := nondegenerate_comp_equiv hM e
  have h' : Uniform2 (pair2 (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2)) := by
    simpa [pair2] using h
  exact (nondegenerate_pair_iff.1 h').2.2

theorem indep_const_unit {Γ₀ Target2 : Type} (c : Γ₀) {B : SampleDomain → Target2} (hB : Loc B) : Indep (fun _ : SampleDomain => c) B := by
  refine ⟨⟨∅, fun _ _ _ => rfl⟩, hB, fun a b => ?_⟩
  by_cases h : c = a
  · subst h
    rw [prob_eq_one (A := fun _ : SampleDomain => c = c) fun _ => rfl, one_mul]
    exact prob_congr fun ω => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · rw [prob_eq_zero (A := fun _ : SampleDomain => c = a) fun _ => h, zero_mul]
    exact prob_eq_zero fun ω h' => h h'.1

theorem mutually_indep_split_pairs {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {Z : ∀ j, SampleDomain → Γ j} {Z' : ∀ j, SampleDomain → Δ j}
    (hP : mutuallyIndep fun j => pair2 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) :
    mutuallyIndep (fun x : ι ⊕ ι => Sum.rec (motive := fun x => SampleDomain → Sum.elim Γ Δ x) Z Z' x) := by
  refine ⟨fun x => ?_, fun c => ?_⟩
  · cases x with
    | inl j => exact (hi j).1
    | inr j => exact (hi j).2.1
  · have e1 : prob (fun ω => ∀ x : ι ⊕ ι, Sum.rec (motive := fun x => SampleDomain → Sum.elim Γ Δ x) Z Z' x ω = c x) =
        prob (fun ω => ∀ j, pair2 (Z j) (Z' j) ω = (c (Sum.inl j), c (Sum.inr j))) := by
      refine prob_congr fun ω => ?_
      simp only [Sum.forall, pair2]
      exact ⟨fun h j => Prod.ext (h.1 j) (h.2 j),
        fun h => ⟨fun a => congrArg Prod.fst (h a), fun b => congrArg Prod.snd (h b)⟩⟩
    have e2 := hP.2 fun j => (c (Sum.inl j), c (Sum.inr j))
    simp only at e2
    refine e1.trans (e2.trans ?_)
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (prob_congr fun ω => ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩).trans
      ((hi j).2.2 (c (Sum.inl j)) (c (Sum.inr j)))

end ZeroEstimates
