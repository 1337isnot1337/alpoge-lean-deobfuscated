/- Reading edition
Defines replacing a process's residues modulo Q while keeping a reference quotient, shows
this preserves locality, congruence, box laws and joint laws, and builds hybrid families
mixing two congruent joint laws.
-/

module

public import P.Auxiliary.J.JointBoxLawShiftAndResidues

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.compat14
open GrowthScale ModularEquidistribution

variable {R : GrowthScale} {σ : Type} [Fintype σ] [DecidableEq σ]

def replaceResidue (Q : ℕ → ℕ) (T X : IntegerProcess) : IntegerProcess := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem loc_replaceResidue (Q : ℕ → ℕ) {T X : IntegerProcess} (hTLoc2 : ∀ i, Loc (T i)) (hXLoc : ∀ i, Loc (X i))
    (i : ℕ) : Loc (replaceResidue Q T X i) :=
  ((hTLoc2 i).pair2 (hXLoc i)).comp fun p : ℤ × ℤ => (Q i : ℤ) * (p.1 / Q i) + p.2 % Q i

theorem modEq_replaceResidue (Q : ℕ → ℕ) (T X : IntegerProcess) (i ω) :
    X i ω ≡ replaceResidue Q T X i ω [ZMOD Q i] := by
  simp [replaceResidue, Int.ModEq]

theorem compatible_replaceResidue {Q : ℕ → ℕ} {X X₂ : IntegerProcess} (h : R.CompatibleOrder Q X₂ X) (T : IntegerProcess) :
    R.CompatibleOrder Q X₂ (replaceResidue Q T X) := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr ⟨(·.trans (modEq_replaceResidue Q T X i ω)), (·.trans (modEq_replaceResidue Q T X i ω).symm)⟩

theorem approx_equal_replaceResidue {Q : ℕ → ℕ} {X X₂ : IntegerProcess} (h : R.CompatibleOrder Q X₂ X) (T : IntegerProcess) :
    R.ApproxEqualProcesses (replaceResidue Q T X₂) (replaceResidue Q T X) := by
  refine h.mono (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω e => hω ?_
  simp only [replaceResidue, e.eq]

theorem refl3 (Q : ℕ → ℕ) (X : IntegerProcess) : R.CompatibleOrder Q X X :=
  R.zero_is_small.congr' (Eventually.of_forall fun i => by simp [Int.ModEq])

theorem symm5 {Q : ℕ → ℕ} {X X₂ : IntegerProcess} (h : R.CompatibleOrder Q X X₂) : R.CompatibleOrder Q X₂ X := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr Int.modEq_comm

theorem trans3 {Q : ℕ → ℕ} {X Y Z : IntegerProcess} (h : R.CompatibleOrder Q X Y) (h' : R.CompatibleOrder Q Y Z) :
    R.CompatibleOrder Q X Z := by
  refine (h.add h').mono (fun _ => measureReal_nonneg) fun i =>
    (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc hω
  exact hω (hc.1.trans hc.2)

theorem indepFun_of_factorization {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : SampleDomain → ℤ}
    {g : SampleDomain → ι → ℤ} {g' : SampleDomain → γ} (h : IndepFun f g pairConsistencyIndicator) (F : (ι → ℤ) → γ)
    (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' pairConsistencyIndicator := by
  obtain rfl : g' = F ∘ g := funext e
  exact h.comp measurable_id (measurable_of_countable F)

theorem boxLaw_indep_replaceResidue {τ : Type} [Fintype τ] {X T : IntegerProcess} {x} {V : τ → IntegerProcess} (hX : R.BoxLaw X x)
    (hT : R.BoxLaw T x) (l : ∀ β i, Loc (V β i)) (hXV : R.ApproxIndependent X V)
    (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) pairConsistencyIndicator)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.BoxLaw (replaceResidue Q T X) x ∧ R.ApproxIndependent (replaceResidue Q T X) V := by
  have hd := small_of_J_mul_le_exp (R := R) (hQ.mono fun _ h => h.2)
  have hTLoc2 : ∀ i, Loc (T i) := hT.1 ()
  have hXLoc : ∀ i, Loc (X i) := hX.1 ()
  rw [show replaceResidue Q T X = constantLift Q • (fun i ω => T i ω / Q i) + fun i ω => X i ω % Q i by
    funext i ω; simp only [replaceResidue, Pi.add_apply, smul_process_apply, constantLift]]
  refine box_indep_of_quotient_remainder (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i)
    (fun i => (hTLoc2 i).comp (· / (Q i : ℤ))) (fun i => (hXLoc i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    ((((hT.box_total_variation_is_small.add hd).add ((nearUniformIndep_of_level hX hXV).add hd))).mono'
      (Eventually.of_forall fun _ => total_variation_nonneg _ _) (hQ.mono fun i h => ?_))
  exact tv_div_mod_le (hTLoc2 i) (hXLoc i) (AuxiliaryTheory.PrimeCoordinates.Loc.stack fun β => l β i) (x i) h.1 (hi i)

theorem jointBoxLaw_update {A : σ → IntegerProcess} {z} (h : R.JointBoxLaw A z) (α : σ) {X : IntegerProcess}
    (hX : R.BoxLaw X (z α)) (hi : R.ApproxIndependent X fun β : {β // β ≠ α} => A β) :
    R.JointBoxLaw (Function.update A α X) z := by
  have h' := ((h.comp (Function.Embedding.subtype fun β => β ≠ α)).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h' using 1 <;> funext β <;> by_cases hβ : β = α
  all_goals first | (subst hβ; simp) | simp [hβ, Equiv.optionSubtypeNe_symm_of_ne hβ]

theorem jointBoxLaw_update_replaceResidue {A : σ → IntegerProcess} {z} (h : R.JointBoxLaw A z) (α : σ) {T : IntegerProcess}
    (hT : R.BoxLaw T (z α)) (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) pairConsistencyIndicator) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.JointBoxLaw (Function.update A α (replaceResidue Q T (A α))) z := by
  obtain ⟨hs, hn⟩ := boxLaw_indep_replaceResidue (h.coordinate2 α) hT (fun β : {β // β ≠ α} => h.1 β)
    (h.approx_indep_of_other_coords α Subtype.val fun β => β.2)
    (fun i => indepFun_of_factorization (hi i) (fun g => (g α, fun β : {β // β ≠ α} => g β)) fun _ => rfl) hQ
  exact jointBoxLaw_update h α hs hn

theorem jointBoxLaw_update_of_approx_equal {A : σ → IntegerProcess} {z} {α : σ} {X X' : IntegerProcess}
    (h : R.JointBoxLaw (Function.update A α X) z) (l : ∀ i, Loc (X' i)) (e : R.ApproxEqualProcesses X X') :
    R.JointBoxLaw (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β i => by
    by_cases hβ : β = α
    · subst hβ; simpa using l i
    · simpa [hβ] using h.1 β i
  refine h.of_close_laws l' (close_laws_of_small_disagreement h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · subst hβ; simpa using e
  · simpa [hβ] using ApproxEqualProcesses.refl2 (R := R) (A β)

omit [Fintype σ] in
theorem piecewise_update_of_notMem {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → IntegerProcess)
    (X : IntegerProcess) : s.piecewise (Function.update C α X) A = s.piecewise C A := by
  funext β
  by_cases hβ : β ∈ s
  · simp [hβ, Function.update_of_ne (ne_of_mem_of_not_mem hβ hα)]
  · simp [hβ]

theorem jointBoxLaw_piecewise_insert {A C : σ → IntegerProcess} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.JointBoxLaw (s.piecewise C A) z) {T : IntegerProcess} (hT : R.BoxLaw T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) pairConsistencyIndicator) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : IntegerProcess}
    (hXLoc : ∀ i, Loc (X i)) (hX : R.CompatibleOrder Q (A α) X) :
    ∀ s ⊆ insert α t, R.JointBoxLaw (s.piecewise (Function.update C α (replaceResidue Q T X)) A) z := by
  intro s hs
  by_cases hα : α ∈ s
  · have hs' : s.erase α ⊆ t := fun β hβ =>
      (Finset.mem_insert.1 (hs (Finset.mem_of_mem_erase hβ))).resolve_left
        (Finset.ne_of_mem_erase hβ)
    have hg := jointBoxLaw_update_replaceResidue (h _ hs') α (by simpa using hT) (Q := Q)
      (fun i => indepFun_of_factorization (hi i)
        (fun g β => if β ∈ s.erase α then g (.inl β) else g (.inr β))
        fun ω => by funext β; by_cases hb : β ∈ s.erase α <;> simp [hb]) (by simpa using hQ)
    convert jointBoxLaw_update_of_approx_equal hg (loc_replaceResidue Q (hT.1 ()) hXLoc)
      (approx_equal_replaceResidue (by simpa using hX) T) using 2
    funext β
    by_cases hb : β = α
    · subst hb; simp [hα]
    · by_cases hbs : β ∈ s <;> simp [hb, hbs]
  · rw [piecewise_update_of_notMem hα]
    exact h s fun β hβ => (Finset.mem_insert.1 (hs hβ)).resolve_left fun e => hα (e ▸ hβ)

theorem exists_compatible_family_on_finset {Z Z₂ : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (h₂ : R.JointBoxLaw Z₂ z)
    (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.CompatibleOrder (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → IntegerProcess, (∀ α i, Loc (C α i)) ∧ (∀ α, R.CompatibleOrder (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.JointBoxLaw (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.JointBoxLaw (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => refl3 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rw [Finset.subset_empty.1 hs, Finset.piecewise_empty] <;> assumption
  | @insert α t hα ih =>
    obtain ⟨C, hC, hCAux, h₁, h₂'⟩ := ih
    obtain ⟨T, hT, hTi⟩ := remove_basic_tensor (Z := Sum.elim C (Sum.elim Z Z₂))
      (by rintro (γ | γ | γ) i; exacts [hC γ i, h.1 γ i, h₂.1 γ i]) (h.2.1 α)
    refine ⟨Function.update C α (replaceResidue (Q α) T (Z α)), fun β i => ?_, fun β => ?_,
      jointBoxLaw_piecewise_insert h₁ hT (fun i => indepFun_of_factorization (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inl)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (refl3 _ _),
      jointBoxLaw_piecewise_insert h₂' hT (fun i => indepFun_of_factorization (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inr)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (symm5 (hc α))⟩
    · by_cases hb : β = α
      · subst hb; simpa using loc_replaceResidue (Q β) (hT.1 ()) (h.1 β) i
      · simpa [hb] using hC β i
    · by_cases hb : β = α
      · subst hb; simpa using compatible_replaceResidue (refl3 (R := R) (Q β) (Z β)) T
      · simpa [hb] using hCAux β

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.compat14
