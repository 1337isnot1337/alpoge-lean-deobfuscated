/- Reading edition
Studies the three-dimensional bracket on Fin 3 vectors, showing proper bracket-closed
surjective subspaces relate coordinates by bracket automorphisms, and transports this
through frame matrices and derivations to transcendence-degree bounds.
-/

import Mathlib
import P.AdditionalResults.D.DifferentialFrameDefinitions
import P.AdditionalResults.L.LegendreTransportEntryVanishing
import P.AdditionalResults.C.CovariantFrameNonsingularity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.S

namespace BracketOrbitTransfer

section Lie

variable {C : Type} [Field C] [CharZero C]

theorem induction_on_basis (P : (Fin 3 → C) → Prop) (hAdd2 : ∀ p q, P p → P q → P (p + q))
    (hSmul15 : ∀ (t : C) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact hAdd2 _ _ (hAdd2 _ _ (hSmul15 _ _ h0) (hSmul15 _ _ h1)) (hSmul15 _ _ h2)

theorem bracket_zero (p : Fin 3 → C) : monoElt p 0 = 0 := by
  ext j; fin_cases j <;> simp [monoElt]

theorem zero_bracket (p : Fin 3 → C) : monoElt 0 p = 0 := by
  ext j; fin_cases j <;> simp [monoElt]

theorem bracket_e1_e2 : monoElt (![1, 0, 0] : Fin 3 → C) ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem bracket_e1_e3 : (1 / 2 : C) • monoElt (![1, 0, 0] : Fin 3 → C) ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem bracket_e3_e2 : (-1 : C) • monoElt (![0, 0, 1] : Fin 3 → C) ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem bracket_e3_e1 : (-1 / 2 : C) • monoElt (![0, 0, 1] : Fin 3 → C) ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem forall_of_ideal_nonzero (P : (Fin 3 → C) → Prop) (hAdd2 : ∀ p q, P p → P q → P (p + q))
    (hSmul15 : ∀ (t : C) p, P p → P (t • p)) (hClosed26 : ∀ r p, P p → P (monoElt r p)) (p : Fin 3 → C)
    (hp : P p) (hNonzero : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply hNonzero; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : C) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact hSmul15 _ _ hp
      · have e : ((p 1)⁻¹ : C) • monoElt ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [monoElt, h1, h2]
        rw [← e]; exact hSmul15 _ _ (hClosed26 _ _ hp)
    · have e : ((2 * p 2)⁻¹ : C) • monoElt ![1, 0, 0] (monoElt ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [monoElt] <;> field_simp
      rw [← e]; exact hSmul15 _ _ (hClosed26 _ _ (hClosed26 _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← bracket_e3_e1]; exact hSmul15 _ _ (hClosed26 _ _ he0)
  have hP001 : P ![0, 0, 1] := by
    rw [← bracket_e3_e2]; exact hSmul15 _ _ (hClosed26 _ _ he1)
  exact induction_on_basis P hAdd2 hSmul15 he0 he1 hP001

variable {ι : Type}

theorem exists_bracket_equiv_of_kernel_incl (h : Submodule C (ι → Fin 3 → C)) (hClosed26 : ∀ u ∈ h, ∀ v ∈ h, bracketField u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) (i k : ι)
    (hKerNe : ∀ u ∈ h, u i = 0 → u k = 0) :
    ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
      (∀ p q, θ (monoElt p q) = monoElt (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i) := by
  choose F hFg hFi using fun p => hsurj i p
  have key : ∀ u ∈ h, F (u i) k = u k := by
    intro u hu
    have hd := h.sub_mem (hFg (u i)) hu
    have := hKerNe _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → C) →ₗ[C] (Fin 3 → C) :=
    { toFun := fun p => F p k
      map_add' := fun p q => by
        have := key _ (h.add_mem (hFg p) (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (h.smul_mem t (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p k := fun _ => rfl
  have hLSurj : Function.Surjective L := by
    intro q
    obtain ⟨u, hu, hUEq⟩ := hsurj k q
    exact ⟨u i, by rw [hL, key u hu, hUEq]⟩
  have hLInj : Function.Injective L := LinearMap.injective_iff_surjective.mpr hLSurj
  have hbij : Function.Bijective L := ⟨hLInj, hLSurj⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p q => ?_, fun u hu => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (hClosed26 _ (hFg p) _ (hFg q))
    simp only [bracketField, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key u hu).symm

theorem eq_top_of_separating_bracket_closed [Fintype ι] (h : Submodule C (ι → Fin 3 → C))
    (hClosed26 : ∀ u ∈ h, ∀ v ∈ h, bracketField u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q)
    (hN : ∀ i k : ι, i ≠ k → ∃ u ∈ h, u i = 0 ∧ u k ≠ 0) : h = ⊤ := by
  classical
  have hPairSep : ∀ a b : ι, a ≠ b → ∀ p, ∃ u ∈ h, u a = 0 ∧ u b = p := by
    intro a b hab
    obtain ⟨u0, hu0, hU0a, hU0b⟩ := hN a b hab
    refine forall_of_ideal_nonzero (fun q => ∃ u ∈ h, u a = 0 ∧ u b = q) ?_ ?_ ?_ (u0 b)
      ⟨u0, hu0, hU0a, rfl⟩ hU0b
    · rintro p q ⟨u, hu, ha, hb⟩ ⟨u', hu', ha', hb'⟩
      exact ⟨u + u', h.add_mem hu hu', by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨u, hu, ha, hb⟩
      exact ⟨t • u, h.smul_mem t hu, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨u, hu, ha, hb⟩
      obtain ⟨w, hw, hwb⟩ := hsurj b r
      refine ⟨bracketField w u, hClosed26 _ hw _ hu, ?_, ?_⟩
      · simp only [bracketField, ha, bracket_zero]
      · simp only [bracketField, hb, hwb]
  have hSepFinset : ∀ (A : Finset ι) (b : ι), b ∉ A → ∀ p, ∃ u ∈ h, u b = p ∧ ∀ a ∈ A, u a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨u, hu, hb⟩ := hsurj b p
      exact ⟨u, hu, hb, by simp⟩
    | @insert a A hAbsLe ih =>
      intro b hb
      have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self _ _)
      have hbNotMem : b ∉ A := fun e => hb (Finset.mem_insert_of_mem e)
      have key : ∀ r q, ∃ u ∈ h, u b = monoElt r q ∧ ∀ x ∈ insert a A, u x = 0 := by
        intro r q
        obtain ⟨w, hw, hwb, hwA⟩ := ih b hbNotMem r
        obtain ⟨z, hz, hza, hzb⟩ := hPairSep a b (Ne.symm hba) q
        refine ⟨bracketField w z, hClosed26 _ hw _ hz, by simp only [bracketField, hwb, hzb], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [bracketField, hza, bracket_zero]
        · simp only [bracketField, hwA x hx, zero_bracket]
      refine induction_on_basis (fun q => ∃ u ∈ h, u b = q ∧ ∀ x ∈ insert a A, u x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨u, hu, hb1, hb2⟩ ⟨u', hu', hUPrimeB, hb2'⟩
        exact ⟨u + u', h.add_mem hu hu', by simp [hb1, hUPrimeB],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨u, hu, hb1, hb2⟩
        exact ⟨t • u, h.smul_mem t hu, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨u, hu, hb1.trans bracket_e1_e2, hb2⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, bracket_e1_e3],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, bracket_e3_e2],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine h.sum_mem fun b _ => ?_
  obtain ⟨u, hu, hb, hz⟩ := hSepFinset (Finset.univ.erase b) b (by simp) (v b)
  have e : u = Pi.single b (v b) := by
    funext x
    by_cases hx : x = b
    · subst hx; simp [hb]
    · rw [hz x (by simp [hx]), Pi.single_eq_of_ne hx]
  rw [← e]; exact hu

end Lie

end BracketOrbitTransfer

theorem orbit_closedness_holds : ModularFiniteness.S.FinitenessStatement := by
  intro C _ _ ι _ h hClosed26 hNonzero hsurj
  classical
  by_contra hcon
  apply hNonzero
  refine BracketOrbitTransfer.eq_top_of_separating_bracket_closed h hClosed26 hsurj fun i k hik => ?_
  by_contra hno
  push_neg at hno
  exact hcon ⟨i, k, hik, BracketOrbitTransfer.exists_bracket_equiv_of_kernel_incl h hClosed26 hsurj i k hno⟩

end ModularFiniteness.S

namespace ModularFiniteness.S

namespace BracketOrbitTransfer

section Omega

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem constantEmbedding_apply (u : ι → Fin 3 → C) (i : ι) (j : Fin 3) :
    copyIndex C K ι u i j = algebraMap C K (u i j) := rfl

theorem omega_zero_derivation (h3f : OmegaLinearInDerivation) (t l s r : K) : omega (C := C) t l s r 0 = 0 := by
  have e := h3f C K t l s r 1 0 0
  simpa using e

def derivationLinearMap (h3f : OmegaLinearInDerivation) (t l s r : ι → K) : Derivation C K K →ₗ[K] (ι → Fin 3 → K) where
  toFun δ := omegaFamily t l s r δ
  map_add' δ δ' := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) 1 δ δ'
    simpa [omegaFamily] using e
  map_smul' f δ := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) f δ 0
    simpa [omegaFamily, omega_zero_derivation h3f] using e

theorem omegaLinearMap_apply (h3f : OmegaLinearInDerivation) (t l s r : ι → K) (δ : Derivation C K K) :
    derivationLinearMap h3f t l s r δ = omegaFamily t l s r δ := rfl

theorem omegaSpan_eq_range (h3f : OmegaLinearInDerivation) (t l s r : ι → K) :
    omegaSpan C t l s r = LinearMap.range (derivationLinearMap (C := C) h3f t l s r) := by
  unfold omegaSpan
  rw [show Set.range (omegaFamily (C := C) t l s r) = Set.range (derivationLinearMap (C := C) h3f t l s r) from rfl,
    ← LinearMap.coe_range, Submodule.span_eq]

theorem mem_iff_exists_derivation (h3f : OmegaLinearInDerivation) (t l s r : ι → K) (v : ι → Fin 3 → K) :
    v ∈ omegaSpan C t l s r ↔ ∃ δ : Derivation C K K, omegaFamily t l s r δ = v := by
  rw [omegaSpan_eq_range h3f]; rfl

theorem bracket_algebraMap (u v : Fin 3 → C) :
    monoElt (fun j => algebraMap C K (u j)) (fun j => algebraMap C K (v j)) =
      fun j => algebraMap C K (monoElt u v j) := by
  funext j; fin_cases j <;> simp [monoElt, map_ofNat]

theorem span_range_scalarExtend_eq_top [Fintype ι] : Submodule.span K (Set.range (copyIndex C K ι)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  have e : v = ∑ i, ∑ j : Fin 3, v i j • copyIndex C K ι (fun a b => if a = i ∧ b = j then (1 : C) else 0) := by
    funext a b
    simp [constantEmbedding_apply, Finset.sum_apply, ite_and, apply_ite (algebraMap C K), Finset.sum_ite_eq]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem omega_eq_zero_of_mem_std (h3a : OmegaVanishesOnFrame) {t l s r : ι → K} {IsDirectSumDecomposition : Set (Derivation C K K)}
    (hs : Std C K ι t l s r IsDirectSumDecomposition) (D : Derivation C K K) (hD : D ∈ IsDirectSumDecomposition) :
    omegaFamily t l s r D = 0 := by
  funext i
  obtain ⟨e1, e2, e3⟩ := hs.frameEquations D hD i
  exact h3a C K (t i) (l i) (s i) (r i) D (hs.s_ne_zero2 i) e1 e2 e3

end Omega

end BracketOrbitTransfer

open BracketOrbitTransfer in
theorem omegaSpan_ne_top_of_low_trdeg (hCubicCase : DerivationRankLeTrdeg) (h3a : OmegaVanishesOnFrame) (h3f : OmegaLinearInDerivation) : OmegaSpanNeTop := by
  intro C K _ _ _ _ _ _ ι _ t l s r IsDirectSumDecomposition hs hr hU
  obtain ⟨hfin, hle⟩ := hCubicCase C K hs.fg
  obtain ⟨D, hD, hD0⟩ := hs.ne
  set ω := derivationLinearMap (C := C) h3f t l s r
  have hsurj : LinearMap.range ω = ⊤ := by rw [← omegaSpan_eq_range h3f]; exact hU
  have hKerNe : LinearMap.ker ω ≠ ⊥ := by
    intro hb
    apply hD0
    have : D ∈ LinearMap.ker ω := omega_eq_zero_of_mem_std h3a hs D hD
    rw [hb] at this
    exact this
  have hrn := LinearMap.finrank_range_add_finrank_ker ω
  rw [hsurj, finrank_top] at hrn
  have hpos : 0 < Module.finrank K (LinearMap.ker ω) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hKerNe (Submodule.finrank_eq_zero.mp h0)
  have hdim : Module.finrank K (ι → Fin 3 → K) = Fintype.card ι * 3 := by
    simp [Module.finrank_pi_fintype]
  have h1 : ((Module.finrank K (Derivation C K K) : ℕ) : ℕ∞) ≤ 3 * (Fintype.card ι : ℕ∞) :=
    hle.trans hr
  have h2 : Module.finrank K (Derivation C K K) ≤ 3 * Fintype.card ι := by exact_mod_cast h1
  omega

open BracketOrbitTransfer in
theorem constants_ne_top_of_span_ne_top (hTopSpan2 : OmegaSpanNeTop) : ConstantPartNeTop := by
  intro C K _ _ _ _ _ _ ι _ t l s r IsDirectSumDecomposition hs hr htop
  apply hTopSpan2 C K ι t l s r IsDirectSumDecomposition hs hr
  rw [eq_top_iff, ← span_range_scalarExtend_eq_top (C := C) (K := K) (ι := ι)]
  rw [Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  have : u ∈ constantSolutions C t l s r := by rw [htop]; trivial
  exact this

open BracketOrbitTransfer in
theorem constant_part_bracket_closed_holds (hDerivSpan2 : OmegaBracketIdentity) (h3f : OmegaLinearInDerivation) : ConstantPartBracketClosed := by
  intro C K _ _ _ _ _ _ ι _ t l s r IsDirectSumDecomposition hs u hu v hWitness
  have hu' : copyIndex C K ι u ∈ omegaSpan C t l s r := hu
  have hv' : copyIndex C K ι v ∈ omegaSpan C t l s r := hWitness
  rw [mem_iff_exists_derivation h3f] at hu' hv'
  obtain ⟨δ, hδ⟩ := hu'
  obtain ⟨δ', hDelta⟩ := hv'
  show copyIndex C K ι (bracketField u v) ∈ omegaSpan C t l s r
  rw [mem_iff_exists_derivation h3f]
  refine ⟨⁅δ, δ'⁆, ?_⟩
  funext i
  have e := hDerivSpan2 C K (t i) (l i) (s i) (r i) δ δ' (hs.s_ne_zero2 i) (hs.lNeZero i) (hs.lNeOne i)
  have e1 : omega (t i) (l i) (s i) (r i) δ = fun j => algebraMap C K (u i j) :=
    congrFun hδ i
  have e2 : omega (t i) (l i) (s i) (r i) δ' = fun j => algebraMap C K (v i j) :=
    congrFun hDelta i
  show omega (t i) (l i) (s i) (r i) ⁅δ, δ'⁆ = fun j => algebraMap C K (monoElt (u i) (v i) j)
  rw [e, e1, e2, bracket_algebraMap]
  funext j
  simp

end ModularFiniteness.S

namespace ModularFiniteness.S

namespace BracketOrbitTransfer

section Stable

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

def coordWeight (D : Derivation C K K) (v : ι → Fin 3 → K) : ι → Fin 3 → K := fun i j => D (v i j)

theorem coordwiseDeriv_mem_omegaSpan (h3a : OmegaVanishesOnFrame) (hDerivSpan2 : OmegaBracketIdentity) (h3f : OmegaLinearInDerivation) {t l s r : ι → K}
    {IsDirectSumDecomposition : Set (Derivation C K K)} (hs : Std C K ι t l s r IsDirectSumDecomposition) (D : Derivation C K K) (hD : D ∈ IsDirectSumDecomposition)
    (v : ι → Fin 3 → K) (hWitness : v ∈ omegaSpan C t l s r) : coordWeight D v ∈ omegaSpan C t l s r := by
  rw [mem_iff_exists_derivation h3f] at hWitness ⊢
  obtain ⟨δ', rfl⟩ := hWitness
  refine ⟨⁅D, δ'⁆, ?_⟩
  have h0 := omega_eq_zero_of_mem_std h3a hs D hD
  funext i
  have e := hDerivSpan2 C K (t i) (l i) (s i) (r i) D δ' (hs.s_ne_zero2 i) (hs.lNeZero i) (hs.lNeOne i)
  have e0 : omega (t i) (l i) (s i) (r i) D = 0 := congrFun h0 i
  show omega (t i) (l i) (s i) (r i) ⁅D, δ'⁆ = fun j => D (omega (t i) (l i) (s i) (r i) δ' j)
  rw [e, e0, zero_bracket]
  funext j
  simp

theorem omegaSpan_le_span_constants (h3a : OmegaVanishesOnFrame) (hDerivSpan2 : OmegaBracketIdentity) (h3f : OmegaLinearInDerivation) [Fintype ι] {t l s r : ι → K}
    {IsDirectSumDecomposition : Set (Derivation C K K)} (hs : Std C K ι t l s r IsDirectSumDecomposition) :
    omegaSpan C t l s r ≤ Submodule.span K (copyIndex C K ι '' (constantSolutions C t l s r : Set (ι → Fin 3 → C))) := by
  classical
  set V := omegaSpan C t l s r
  set W := Submodule.span K (copyIndex C K ι '' (constantSolutions C t l s r : Set (ι → Fin 3 → C)))
  let supp : (ι → Fin 3 → K) → Finset (ι × Fin 3) :=
    fun v => Finset.univ.filter fun p => v p.1 p.2 ≠ 0
  have hMemSupp : ∀ v p, p ∈ supp v ↔ v p.1 p.2 ≠ 0 := fun v p => by simp [supp]
  have hSuppNonempty : ∀ v : ι → Fin 3 → K, v ≠ 0 → ∃ p, p ∈ supp v := by
    intro v hv2
    by_contra hno
    push_neg at hno
    apply hv2
    funext i j
    by_contra hNonzero
    exact hno (i, j) ((hMemSupp v (i, j)).mpr hNonzero)
  suffices H : ∀ n : ℕ, ∀ v ∈ V, (supp v).card ≤ n → v ∈ W from fun v hWitness => H _ v hWitness le_rfl
  intro n
  induction n with
  | zero =>
    intro v _ hc
    have : v = 0 := by
      by_contra hv2
      obtain ⟨p, hp⟩ := hSuppNonempty v hv2
      have := Finset.card_pos.mpr ⟨_, hp⟩
      omega
    rw [this]; exact W.zero_mem
  | succ n ih =>
    intro v hWitness hc
    by_cases hA : ∃ w ∈ V, w ≠ 0 ∧ supp w ⊆ supp v ∧ (supp w).card < (supp v).card
    · obtain ⟨w, hwV, hw0, hws, hwc⟩ := hA
      have hwMemW : w ∈ W := ih w hwV (by omega)
      obtain ⟨p, hp⟩ := hSuppNonempty w hw0
      have hwp : w p.1 p.2 ≠ 0 := (hMemSupp w p).mp hp
      set c := v p.1 p.2 / w p.1 p.2 with hcDef
      have hv' : v - c • w ∈ V := V.sub_mem hWitness (V.smul_mem c hwV)
      have hsub : supp (v - c • w) ⊆ (supp v).erase p := by
        intro q hq
        rw [hMemSupp] at hq
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hqp
          apply hq
          rw [hqp]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcDef, div_mul_cancel₀ _ hwp,
            sub_self]
        · rw [hMemSupp]
          intro hvAux
          apply hq
          have hwq : w q.1 q.2 = 0 := by
            by_contra hNonzero
            exact (hMemSupp v q).mp (hws ((hMemSupp w q).mpr hNonzero)) hvAux
          simp [hvAux, hwq]
      have hcard : (supp (v - c • w)).card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hws hp)] at h1
        omega
      have := W.add_mem (ih _ hv' hcard) (W.smul_mem c hwMemW)
      simpa using this
    · by_cases hv2 : v = 0
      · rw [hv2]; exact W.zero_mem
      obtain ⟨p, hp⟩ := hSuppNonempty v hv2
      have hvp : v p.1 p.2 ≠ 0 := (hMemSupp v p).mp hp
      set u := (v p.1 p.2)⁻¹ • v with huDef
      have huV : u ∈ V := V.smul_mem _ hWitness
      have hUAtP : u p.1 p.2 = 1 := by simp [huDef, hvp]
      have hconst : ∀ D ∈ IsDirectSumDecomposition, coordWeight D u = 0 := by
        intro D hD
        by_contra hNonzero
        have hSuppSubset : supp (coordWeight D u) ⊆ supp v := by
          intro q hq
          rw [hMemSupp] at hq
          rw [hMemSupp]
          intro hvAux
          apply hq
          simp [coordWeight, huDef, hvAux]
        apply hA
        refine ⟨coordWeight D u, coordwiseDeriv_mem_omegaSpan h3a hDerivSpan2 h3f hs D hD u huV, hNonzero, hSuppSubset, ?_⟩
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hSuppSubset]
        refine ⟨p, hp, ?_⟩
        rw [hMemSupp]
        simp [coordWeight, hUAtP]
      have hKerNe : ∀ (i : ι) (j : Fin 3), ∃ c : C, algebraMap C K c = u i j := by
        intro i j
        refine hs.ker (u i j) fun D hD => ?_
        have := congrFun (congrFun (hconst D hD) i) j
        simpa [coordWeight] using this
      choose c hc using hKerNe
      have hcu : copyIndex C K ι c = u := by funext i j; exact hc i j
      have hcMem : c ∈ constantSolutions C t l s r := by
        show copyIndex C K ι c ∈ V
        rw [hcu]; exact huV
      have hvu : v = v p.1 p.2 • copyIndex C K ι c := by
        rw [hcu, huDef, smul_smul, mul_inv_cancel₀ hvp, one_smul]
      rw [hvu]
      exact W.smul_mem _ (Submodule.subset_span ⟨c, hcMem, rfl⟩)

end Stable

end BracketOrbitTransfer

open BracketOrbitTransfer in
theorem omegaSpan_eq_span_constants (h3a : OmegaVanishesOnFrame) (hDerivSpan2 : OmegaBracketIdentity) (h3f : OmegaLinearInDerivation) : OmegaSpanDescends := by
  intro C K _ _ _ _ _ _ ι _ t l s r IsDirectSumDecomposition hs
  apply le_antisymm
  · exact omegaSpan_le_span_constants h3a hDerivSpan2 h3f hs
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hu

end ModularFiniteness.S

namespace ModularFiniteness.S

namespace BracketOrbitTransfer

section SupportBounds

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem bracket_add_left (p p' q : Fin 3 → K) : monoElt (p + p') q = monoElt p q + monoElt p' q := by
  funext j; fin_cases j <;> simp [monoElt] <;> ring

theorem bracket_smul_left (c : K) (p q : Fin 3 → K) : monoElt (c • p) q = c • monoElt p q := by
  funext j; fin_cases j <;> simp [monoElt] <;> ring

theorem bracket_add_right (p q q' : Fin 3 → K) : monoElt p (q + q') = monoElt p q + monoElt p q' := by
  funext j; fin_cases j <;> simp [monoElt] <;> ring

theorem bracket_smul_right (c : K) (p q : Fin 3 → K) : monoElt p (c • q) = c • monoElt p q := by
  funext j; fin_cases j <;> simp [monoElt] <;> ring

def bracketBilin2 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K monoElt bracket_add_left bracket_smul_left bracket_add_right bracket_smul_right

theorem bracketBilin_apply (p q : Fin 3 → K) : bracketBilin2 p q = monoElt p q := rfl

noncomputable def baseChangeMatrix (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : Matrix (Fin 3) (Fin 3) K :=
  (LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K)

theorem baseChangeMatrix_mulVec_algebraMap (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (q : Fin 3 → C) :
    baseChangeMatrix (K := K) θ *ᵥ (fun j => algebraMap C K (q j)) = fun j => algebraMap C K (θ q j) := by
  funext j
  show ((LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K) *ᵥ (algebraMap C K ∘ q)) j = _
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

theorem single_eq_algebraMap_single (a : Fin 3) :
    (Pi.single a (1 : K) : Fin 3 → K) = fun j => algebraMap C K ((Pi.single a (1 : C) : Fin 3 → C) j) := by
  funext j
  by_cases h : j = a
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem bracket_baseChangeMatrix_mulVec (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (monoElt p q) = monoElt (θ p) (θ q))
    (p q : Fin 3 → K) : monoElt (baseChangeMatrix θ *ᵥ p) (baseChangeMatrix θ *ᵥ q) = baseChangeMatrix θ *ᵥ monoElt p q := by
  have key : (bracketBilin2 (K := K)).compl₁₂ (baseChangeMatrix (K := K) θ).mulVecLin (baseChangeMatrix (K := K) θ).mulVecLin =
      (bracketBilin2 (K := K)).compr₂ (baseChangeMatrix (K := K) θ).mulVecLin := by
    refine LinearMap.ext_basis (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) fun a b => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
      Pi.basisFun_apply, bracketBilin_apply]
    rw [single_eq_algebraMap_single (C := C) a, single_eq_algebraMap_single (C := C) b, baseChangeMatrix_mulVec_algebraMap, baseChangeMatrix_mulVec_algebraMap, bracket_algebraMap,
      bracket_algebraMap, baseChangeMatrix_mulVec_algebraMap, hθ]
  have := LinearMap.congr_fun₂ key p q
  simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
    bracketBilin_apply] using this

theorem adMatrix_mulVec (p x : Fin 3 → K) : adMatrix p *ᵥ x = monoElt p x := by
  funext j
  fin_cases j <;> simp [adMatrix, monoElt, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem adjoint_mulVec_conj (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (monoElt p q) = monoElt (θ p) (θ q))
    (q : Fin 3 → K) : adMatrix (baseChangeMatrix θ *ᵥ q) * baseChangeMatrix θ = baseChangeMatrix θ * adMatrix q := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adMatrix_mulVec, adMatrix_mulVec, bracket_baseChangeMatrix_mulVec θ hθ]

theorem map_deriv_mul (δ : Derivation C K K) (X Y : Matrix (Fin 3) (Fin 3) K) :
    (X * Y).map δ = X.map δ * Y + X * Y.map δ := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem map_derivation_baseChangeMatrix (δ : Derivation C K K) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) :
    (baseChangeMatrix (K := K) θ).map δ = 0 := by
  ext a b
  simp [baseChangeMatrix]

theorem map_derivation_one (δ : Derivation C K K) : (1 : Matrix (Fin 3) (Fin 3) K).map δ = 0 := by
  ext a b
  by_cases h : a = b <;> simp [h]

noncomputable def transportMatrix {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (t s r : ι → K) (i k : ι) :
    Matrix (Fin 3) (Fin 3) K :=
  frameMatrix2 (t k) (s k) (r k) * baseChangeMatrix θ * (frameMatrix2 (t i) (s i) (r i))⁻¹

theorem transportMatrix_derivation_eq (hDetFormula : FrameMatrixDetHalf) (hTangent6 : FrameMatrixDerivationFormula) {ι : Type} [Fintype ι] {t l s r : ι → K}
    {IsDirectSumDecomposition : Set (Derivation C K K)} (hs : Std C K ι t l s r IsDirectSumDecomposition)
    (hU : omegaSpan C t l s r = Submodule.span K (copyIndex C K ι '' (constantSolutions C t l s r : Set (ι → Fin 3 → C))))
    (i k : ι) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (monoElt p q) = monoElt (θ p) (θ q))
    (hRelation37 : ∀ u ∈ constantSolutions C t l s r, u k = θ (u i)) (δ : Derivation C K K) :
    (transportMatrix θ t s r i k).map δ =
      δ (l k) • (CyclicIsogenyBounds.M.legendreConnectionMatrix (l k) * transportMatrix θ t s r i k) - δ (l i) • (transportMatrix θ t s r i k * CyclicIsogenyBounds.M.legendreConnectionMatrix (l i)) := by
  have hVkEq : ∀ v ∈ omegaSpan C t l s r, v k = baseChangeMatrix θ *ᵥ v i := by
    intro v hWitness
    rw [hU] at hWitness
    induction hWitness using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      show (fun j => algebraMap C K (u k j)) = baseChangeMatrix θ *ᵥ (fun j => algebraMap C K (u i j))
      rw [hRelation37 u hu, baseChangeMatrix_mulVec_algebraMap]
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy, Matrix.mulVec_add]
    | smul a x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx, Matrix.mulVec_smul]
  have hOmegaEq : omega (t k) (l k) (s k) (r k) δ = baseChangeMatrix θ *ᵥ omega (t i) (l i) (s i) (r i) δ :=
    hVkEq _ (Submodule.subset_span ⟨δ, rfl⟩)
  have hDetUnit15 : IsUnit (frameMatrix2 (t i) (s i) (r i)).det := by
    rw [hDetFormula K (t i) (s i) (r i) (hs.s_ne_zero2 i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hMN := Matrix.mul_nonsing_inv _ hDetUnit15
  have hNM := Matrix.nonsing_inv_mul _ hDetUnit15
  set Mi := frameMatrix2 (t i) (s i) (r i) with hDetUnit14
  set mk2 := frameMatrix2 (t k) (s k) (r k) with hMk
  set miInv := Mi⁻¹ with hRewrite12
  set thetaMatrix := baseChangeMatrix (K := K) θ with hTLeH
  have hInvMapDeriv : miInv.map δ = -(miInv * (Mi.map δ * miInv)) := by
    have e := map_deriv_mul δ Mi miInv
    rw [hMN, map_derivation_one] at e
    have e2 : miInv * (Mi.map δ * miInv + Mi * miInv.map δ) = 0 := by rw [← e, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc miInv Mi, hNM, Matrix.one_mul] at e2
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e2
  have hi := hTangent6 C K (t i) (l i) (s i) (r i) δ (hs.s_ne_zero2 i) (hs.lNeZero i) (hs.lNeOne i)
  have hk := hTangent6 C K (t k) (l k) (s k) (r k) δ (hs.s_ne_zero2 k) (hs.lNeZero k) (hs.lNeOne k)
  rw [hOmegaEq] at hk
  rw [← hDetUnit14] at hi
  rw [← hMk] at hk
  have hcomm := adjoint_mulVec_conj θ hθ (omega (t i) (l i) (s i) (r i) δ)
  have hcomm' : ∀ X : Matrix (Fin 3) (Fin 3) K,
      adMatrix (thetaMatrix *ᵥ omega (t i) (l i) (s i) (r i) δ) * (thetaMatrix * X) =
        thetaMatrix * (adMatrix (omega (t i) (l i) (s i) (r i) δ) * X) := by
    intro X; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have hInvMulCancel : ∀ X : Matrix (Fin 3) (Fin 3) K, miInv * (Mi * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
  show (mk2 * thetaMatrix * miInv).map δ = δ (l k) • (CyclicIsogenyBounds.M.legendreConnectionMatrix (l k) * (mk2 * thetaMatrix * miInv)) -
    δ (l i) • (mk2 * thetaMatrix * miInv * CyclicIsogenyBounds.M.legendreConnectionMatrix (l i))
  rw [map_deriv_mul, map_deriv_mul, map_derivation_baseChangeMatrix, hInvMapDeriv, hk, hi]
  simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_neg, hcomm', hInvMulCancel, hMN, Matrix.mul_one]
  abel

end SupportBounds

end BracketOrbitTransfer

end ModularFiniteness.S

namespace ModularFiniteness.S

namespace BracketOrbitTransfer

section CoordinateWeights

open Matrix

theorem intermediateField_fg_of_tower {C L K : Type} [Field C] [Field L] [Field K] [Algebra C L] [Algebra C K]
    [Algebra L K] [IsScalarTower C L K] (h : (⊤ : IntermediateField C K).FG) :
    (⊤ : IntermediateField L K).FG := by
  haveI : Algebra.EssFiniteType C K := IntermediateField.fg_top_iff.mp h
  haveI : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp C L K
  exact IntermediateField.fg_top L K

theorem finite_of_fg_of_algebraic {L K : Type} [Field L] [Field K] [Algebra L K]
    (hfg : (⊤ : IntermediateField L K).FG) (halg : Algebra.IsAlgebraic L K) : Module.Finite L K := by
  obtain ⟨T, hT⟩ := hfg
  haveI : FiniteDimensional L (IntermediateField.adjoin L (T : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv).toLinearEquiv

theorem isAlgebraic_of_le3 {C K : Type} [Field C] [Field K] [Algebra C K] {ackermannBound2 : IntermediateField C K}
    (baseField11 : IntermediateField C K) (L' : IntermediateField ackermannBound2 K) (hle : ∀ y ∈ baseField11, y ∈ L')
    [Algebra.IsAlgebraic baseField11 K] : Algebra.IsAlgebraic L' K := by
  let f : baseField11 →+* L' :=
    { toFun := fun y => ⟨y.1, hle y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  letI : Algebra baseField11 L' := f.toAlgebra
  haveI : IsScalarTower baseField11 L' K := IsScalarTower.of_algebraMap_eq fun y => rfl
  exact Algebra.IsAlgebraic.extendScalars (R := baseField11)
    (fun a b hab => Subtype.ext (congrArg Subtype.val hab :))

theorem exists_subfield_transcendental_finite {C K : Type} [Field C] [Field K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) :
    ∃ ackermannBound2 : IntermediateField C K, A \ {x} ⊆ ackermannBound2 ∧ Transcendental ackermannBound2 x ∧
      Module.Finite (IntermediateField.adjoin ackermannBound2 {x}) K ∧ (⊤ : IntermediateField ackermannBound2 K).FG := by
  obtain ⟨B, hAB, hB⟩ := exists_isTranscendenceBasis_superset hA
  have hxB : x ∈ B := hAB hx
  refine ⟨IntermediateField.adjoin C (B \ {x}), ?_, ?_, ?_, intermediateField_fg_of_tower hfg⟩
  · exact fun y hy => IntermediateField.subset_adjoin C _ ⟨hAB hy.1, hy.2⟩
  · rw [IntermediateField.transcendental_adjoin_iff]
    have h1 := hB.1.transcendental_adjoin (s := {b : B | b.1 ≠ x}) (i := ⟨x, hxB⟩) (by simp)
    have hImageEq22 : (Subtype.val '' {b : B | b.1 ≠ x} : Set K) = B \ {x} := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
      · rintro ⟨hyMem, hyx⟩; exact ⟨⟨y, hyMem⟩, hyx, rfl⟩
    rw [hImageEq22] at h1
    exact h1
  · set ackermannBound2 := IntermediateField.adjoin C (B \ {x})
    set L' := IntermediateField.adjoin ackermannBound2 ({x} : Set K)
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin C B) K := by
      have := hB.isAlgebraic_field
      rwa [Subtype.range_coe] at this
    have hle : ∀ y ∈ IntermediateField.adjoin C B, y ∈ L' := by
      intro y hy
      have : y ∈ L'.restrictScalars C := by
        rw [IntermediateField.adjoin_adjoin_left]
        exact IntermediateField.adjoin.mono C _ _ (Set.subset_sdiff_union _ _) hy
      exact this
    haveI := isAlgebraic_of_le3 (IntermediateField.adjoin C B) L' hle
    exact finite_of_fg_of_algebraic (intermediateField_fg_of_tower (L := L') (intermediateField_fg_of_tower (L := ackermannBound2) hfg)) inferInstance

theorem exists_derivation_dual (hLift46 : DerivationExistsTranscendental) {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ (ackermannBound2 : IntermediateField C K) (_ : CharZero ackermannBound2) (hInvol : Derivation ackermannBound2 K K),
      (∀ y ∈ A, y ≠ x → hInvol y = 0) ∧ hInvol x = 1 ∧ CyclicIsogenyBounds.M.AdmissibleSetup x hInvol x := by
  obtain ⟨ackermannBound2, hsub, hTrdeg2, hfin, hfg'⟩ := exists_subfield_transcendental_finite hfg A hA x hx
  haveI hcz : CharZero ackermannBound2 :=
    ⟨fun a b hab => Nat.cast_injective (R := K) (by simpa using congrArg Subtype.val hab)⟩
  obtain ⟨hInvol, hBound⟩ := hLift46 ackermannBound2 K hfg' x hTrdeg2
  refine ⟨ackermannBound2, hcz, hInvol, fun y hy hyx => ?_, hBound, hTrdeg2, hfin, by rw [hBound]; exact one_ne_zero, h0, h1⟩
  have hyk : y ∈ ackermannBound2 := hsub ⟨hy, hyx⟩
  have := hInvol.map_algebraMap ⟨y, hyk⟩
  simpa using this

theorem trdeg_pair_le_one_of_not_indep {C K : Type} [Field C] [Field K] [Algebra C K] (a b : K)
    (h : a ≠ b → ¬ AlgebraicIndepOn C id ({a, b} : Set K)) : growthRate C ({a, b} : Set K) ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    rw [Set.pair_eq_singleton]
    exact (Matroid.eRk_le_encard _ _).trans (by simp)
  · have hfin : ({a, b} : Set K).Finite := Set.toFinite _
    have hni : ¬ (AlgebraicIndependent.matroid C K).Indep {a, b} := h hab
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite hfin, Set.encard_pair hab] at hni
    have hle : growthRate C ({a, b} : Set K) ≤ 2 :=
      (Matroid.eRk_le_encard _ _).trans_eq (Set.encard_pair hab)
    have hlt : growthRate C ({a, b} : Set K) < 2 := lt_of_le_of_ne hle hni
    rwa [← one_add_one_eq_two, ENat.lt_add_one_iff ENat.one_ne_top] at hlt

end CoordinateWeights

end BracketOrbitTransfer

end ModularFiniteness.S

namespace ModularFiniteness.S

namespace BracketOrbitTransfer

section AlgebraicIndependence

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem frameMatrix_mulVec_zero (t s r : K) (y : Fin 3 → K) :
    (frameMatrix2 t s r *ᵥ y) 0 = (y 0 + t * y 1 + t ^ 2 * y 2) / s := by
  simp [frameMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem transportMatrix_entry_zero_two (hDetFormula : FrameMatrixDetHalf) (hInvariance : FrameMatrixQuadraticVector) {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C))
    (t s r : ι → K) (i k : ι) (hsi : s i ≠ 0) :
    transportMatrix θ t s r i k 0 2 =
      (s i)⁻¹ * (frameMatrix2 (t k) (s k) (r k) *ᵥ (baseChangeMatrix θ *ᵥ ![t i ^ 2, -2 * t i, 1])) 0 := by
  have hDetUnit15 : IsUnit (frameMatrix2 (t i) (s i) (r i)).det := by
    rw [hDetFormula K (t i) (s i) (r i) hsi]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hNM := Matrix.nonsing_inv_mul _ hDetUnit15
  have hw := hInvariance K (t i) (s i) (r i) hsi
  have hN : (frameMatrix2 (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, 1] = (s i)⁻¹ • ![t i ^ 2, -2 * t i, 1] := by
    have h1 : (frameMatrix2 (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, s i] = ![t i ^ 2, -2 * t i, 1] := by
      rw [← hw]
      unfold frameApply
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    have e3 : (![0, 0, 1] : Fin 3 → K) = (s i)⁻¹ • ![0, 0, s i] := by
      funext j; fin_cases j <;> simp [hsi]
    rw [e3, Matrix.mulVec_smul, h1]
  have hcol : transportMatrix θ t s r i k 0 2 = (transportMatrix θ t s r i k *ᵥ ![0, 0, 1]) 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol, transportMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem single_zero_one_ne_zero : (Pi.single 0 (1 : C) : Fin 3 → C) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

theorem toMatrix_col_zero_eq (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (j : Fin 3) :
    LinearMap.toMatrix' θ.toLinearMap j 0 = θ (Pi.single 0 (1 : C) : Fin 3 → C) j := by
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem not_indep_of_quadratic_relation (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (firstElt transcElt : K) (hTransc5 : Transcendental C transcElt)
    (hNonzero : firstElt ≠ transcElt)
    (hrel : (baseChangeMatrix θ *ᵥ ![firstElt ^ 2, -2 * firstElt, 1]) 0 + transcElt * (baseChangeMatrix θ *ᵥ ![firstElt ^ 2, -2 * firstElt, 1]) 1 +
      transcElt ^ 2 * (baseChangeMatrix θ *ᵥ ![firstElt ^ 2, -2 * firstElt, 1]) 2 = 0) :
    ¬ AlgebraicIndepOn C id ({firstElt, transcElt} : Set K) := by
  intro hind
  have hnot : firstElt ∉ ({transcElt} : Set K) := hNonzero
  obtain ⟨_, hTrdeg2⟩ := (AlgebraicIndepOn.insert_iff hnot).mp hind
  rw [Set.image_id] at hTrdeg2
  let φ : Fin 3 → K := fun a => baseChangeMatrix θ 0 a + transcElt * baseChangeMatrix θ 1 a + transcElt ^ 2 * baseChangeMatrix θ 2 a
  have hmem : ∀ (j a : Fin 3), baseChangeMatrix (K := K) θ j a ∈ Algebra.adjoin C ({transcElt} : Set K) :=
    fun j a => Subalgebra.algebraMap_mem _ _
  have hGenMem : transcElt ∈ Algebra.adjoin C ({transcElt} : Set K) := Algebra.subset_adjoin rfl
  have hPhiMem : ∀ a, φ a ∈ Algebra.adjoin C ({transcElt} : Set K) := fun a =>
    add_mem (add_mem (hmem 0 a) (mul_mem hGenMem (hmem 1 a))) (mul_mem (pow_mem hGenMem 2) (hmem 2 a))
  have hQuadratic : φ 0 * firstElt ^ 2 + (-2 * φ 1) * firstElt + φ 2 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hrel
    simp only [φ]
    linear_combination hrel
  let b : Fin 3 → K := ![φ 0, -(φ 1 + φ 1), φ 2]
  have hBasisMem : ∀ j, b j ∈ Algebra.adjoin C ({transcElt} : Set K) := by
    intro j
    fin_cases j
    · exact hPhiMem 0
    · exact neg_mem (add_mem (hPhiMem 1) (hPhiMem 1))
    · exact hPhiMem 2
  let a : Fin 3 → Algebra.adjoin C ({transcElt} : Set K) := fun j => ⟨b j, hBasisMem j⟩
  let p : Polynomial (Algebra.adjoin C ({transcElt} : Set K)) :=
    Polynomial.C (a 0) * Polynomial.X ^ 2 + Polynomial.C (a 1) * Polynomial.X +
      Polynomial.C (a 2)
  have hp2 : p.coeff 2 = a 0 := by
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have hPhiZero : φ 0 = 0 := congrArg Subtype.val h0
    set Θ := LinearMap.toMatrix' θ.toLinearMap with hΘ
    let q : Polynomial C := Polynomial.C (Θ 0 0) + Polynomial.C (Θ 1 0) * Polynomial.X +
      Polynomial.C (Θ 2 0) * Polynomial.X ^ 2
    have hq : Polynomial.aeval transcElt q = φ 0 := by
      simp [q, φ, baseChangeMatrix, hΘ]
      ring
    have hqNe11 : q = 0 := by
      by_contra hqNe11
      exact hTransc5 ⟨q, hqNe11, hq.trans hPhiZero⟩
    have c0 : Θ 0 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 0) hqNe11
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c1 : Θ 1 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 1) hqNe11
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c2 : Θ 2 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 2) hqNe11
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    apply single_zero_one_ne_zero (C := C)
    apply θ.injective
    rw [map_zero]
    funext j
    fin_cases j
    · rw [← toMatrix_col_zero_eq]; exact c0
    · rw [← toMatrix_col_zero_eq]; exact c1
    · rw [← toMatrix_col_zero_eq]; exact c2
  have hp0 : p ≠ 0 := fun h => ha0 (by rw [← hp2, h, Polynomial.coeff_zero])
  have heval : Polynomial.aeval firstElt p = 0 := by
    simp only [p, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      Subalgebra.algebraMap_eq]
    change φ 0 * firstElt ^ 2 + -(φ 1 + φ 1) * firstElt + φ 2 = 0
    linear_combination hQuadratic
  exact hTrdeg2 ⟨p, hp0, heval⟩

theorem baseChangeMatrix_ne_zero (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : baseChangeMatrix (K := K) θ ≠ 0 := by
  intro h
  have e := baseChangeMatrix_mulVec_algebraMap (K := K) θ (Pi.single 0 (1 : C) : Fin 3 → C)
  rw [h, Matrix.zero_mulVec] at e
  apply single_zero_one_ne_zero (C := C)
  apply θ.injective
  rw [map_zero]
  funext j
  have := congrFun e j
  simp only [Pi.zero_apply] at this
  exact (algebraMap C K).injective (by rw [← this, Pi.zero_apply, map_zero])

end AlgebraicIndependence

end BracketOrbitTransfer

open BracketOrbitTransfer Matrix in
theorem tangent_lift_holds (hLift46 : DerivationExistsTranscendental) (hDetFormula : FrameMatrixDetHalf) (hInvariance : FrameMatrixQuadraticVector) (hTangent6 : FrameMatrixDerivationFormula) : TwoPointDegreeBound := by
  intro C K _ _ _ _ _ _ ι _ t l s r IsDirectSumDecomposition hs hU i k _ θ hθ hRelation37
  classical
  have hStep := transportMatrix_derivation_eq hDetFormula hTangent6 hs hU i k θ hθ hRelation37
  have hIndepSingleton : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.lTranscendental i)
  constructor
  · apply trdeg_pair_le_one_of_not_indep
    intro htne hind
    obtain ⟨ackermannBound2, _, hInvol, _, _, hImageEq22⟩ :=
      exists_derivation_dual hLift46 hs.fg {l i} hIndepSingleton (l i) rfl (hs.lNeZero i) (hs.lNeOne i)
    have hM2 := CyclicIsogenyBounds.M.transport_upper_right_eq_zero ackermannBound2 K (l i) hInvol (l i) (l k) hImageEq22 (hs.lNeZero k) (hs.lNeOne k)
      (transportMatrix θ t s r i k) (hStep (hInvol.restrictScalars C))
    rw [transportMatrix_entry_zero_two hDetFormula hInvariance θ t s r i k (hs.s_ne_zero2 i), frameMatrix_mulVec_zero] at hM2
    have hrel := (mul_eq_zero.mp hM2).resolve_left (inv_ne_zero (hs.s_ne_zero2 i))
    have hQuadratic := (div_eq_zero_iff.mp hrel).resolve_right (hs.s_ne_zero2 k)
    exact not_indep_of_quadratic_relation θ (t i) (t k) (hs.tTranscendental k) htne hQuadratic hind
  · apply trdeg_pair_le_one_of_not_indep
    intro depth hind
    obtain ⟨ackermannBound2, _, hInvol, hBase, hLevel6, hImageEq22⟩ :=
      exists_derivation_dual hLift46 hs.fg {l i, l k} hind (l k) (by simp) (hs.lNeZero k) (hs.lNeOne k)
    have hli : hInvol (l i) = 0 := hBase (l i) (by simp) depth
    have hE := hStep (hInvol.restrictScalars C)
    simp only [Derivation.restrictScalars_apply, hli, hLevel6, zero_smul, sub_zero, one_smul,
      Derivation.coe_restrictScalars] at hE
    have hMk : IsUnit (frameMatrix2 (t k) (s k) (r k)).det := by
      rw [hDetFormula K (t k) (s k) (r k) (hs.s_ne_zero2 k)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have hDetUnit14 : IsUnit (frameMatrix2 (t i) (s i) (r i)).det := by
      rw [hDetFormula K (t i) (s i) (r i) (hs.s_ne_zero2 i)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c, (fun a => transportMatrix θ t s r i k a c) ≠ 0 := by
      by_contra hEvalZero34
      push_neg at hEvalZero34
      have hDefectZero : transportMatrix θ t s r i k = 0 := by
        ext a c
        exact congrFun (hEvalZero34 c) a
      apply baseChangeMatrix_ne_zero (K := K) θ
      have e : (frameMatrix2 (t k) (s k) (r k))⁻¹ * transportMatrix θ t s r i k * frameMatrix2 (t i) (s i) (r i) =
          baseChangeMatrix θ := by
        rw [transportMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMk,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDetUnit14, Matrix.mul_one]
      rw [← e, hDefectZero, Matrix.mul_zero, Matrix.zero_mul]
    apply CyclicIsogenyBounds.M.covariant_frame_det_ne_zero ackermannBound2 K (l k) hInvol (l k) hImageEq22 _ hc
    apply Matrix.det_eq_zero_of_column_eq_zero 1
    intro a
    have e := congrFun (congrFun hE a) c
    simp only [Matrix.map_apply] at e
    show hInvol (transportMatrix θ t s r i k a c) -
      hInvol (l k) * (CyclicIsogenyBounds.M.legendreConnectionMatrix (l k) *ᵥ fun a => transportMatrix θ t s r i k a c) a = 0
    rw [e, hLevel6, one_mul, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct]

end ModularFiniteness.S

namespace ModularFiniteness.S

namespace BracketOrbitTransfer

section TraceBoundedConjugatesInSet

open Matrix

theorem cross_self2 {R : Type} [CommRing R] (p : Fin 3 → R) : monoElt p p = 0 := by
  funext j; fin_cases j <;> simp [monoElt] <;> ring

theorem bracket_linear_comb {R : Type} [CommRing R] (a b c d : R) (x y : Fin 3 → R) :
    monoElt (a • x + b • y) (c • x + d • y) = (a * d - b * c) • monoElt x y := by
  funext j; fin_cases j <;> simp [monoElt] <;> ring

theorem bracket_smul_left_ring {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : monoElt (c • p) q = c • monoElt p q := by
  funext j; fin_cases j <;> simp [monoElt] <;> ring

theorem bracket_smul_right_ring {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : monoElt p (c • q) = c • monoElt p q := by
  funext j; fin_cases j <;> simp [monoElt] <;> ring

theorem exists_eigenvector_of_proper_subalgebra {C : Type} [Field C] (P : Submodule C (Fin 3 → C)) (hP : P ≠ ⊤)
    (hClosed26 : ∀ p ∈ P, ∀ p' ∈ P, monoElt p p' ∈ P) :
    ∃ q : Fin 3 → C, q ≠ 0 ∧ ∀ p ∈ P, ∃ c : C, monoElt p q = c • q := by
  classical
  by_cases hab : ∀ p ∈ P, ∀ p' ∈ P, monoElt p p' = 0
  · by_cases h0 : P = ⊥
    · refine ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, fun p hp => ⟨0, ?_⟩⟩
      rw [h0, Submodule.mem_bot] at hp
      subst hp
      funext j; fin_cases j <;> simp [monoElt]
    · obtain ⟨q, hq, hqNe11⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      exact ⟨q, hqNe11, fun p hp => ⟨0, by rw [hab p hp q hq, zero_smul]⟩⟩
  · push_neg at hab
    obtain ⟨p1, hp1, p2, hp2, hq⟩ := hab
    have hli : LinearIndependent C ![p1, p2] := by
      rw [LinearIndependent.pair_iff]
      intro a b hAB2
      by_contra hNonzero
      apply hq
      rcases not_and_or.mp hNonzero with ha | hb
      · have e : p1 = (-(b / a)) • p2 := by
          have : a • p1 = -(b • p2) := eq_neg_of_add_eq_zero_left hAB2
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ ha, one_smul]
        rw [e, bracket_smul_left_ring, cross_self2, smul_zero]
      · have e : p2 = (-(a / b)) • p1 := by
          have : b • p2 = -(a • p1) := eq_neg_of_add_eq_zero_right hAB2
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ hb, one_smul]
        rw [e, bracket_smul_right_ring, cross_self2, smul_zero]
    have hle : Submodule.span C (Set.range ![p1, p2]) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact hp1
      · exact hp2
    have hfr : Module.finrank C (Submodule.span C (Set.range ![p1, p2])) = 2 := by
      rw [finrank_span_eq_card hli]; simp
    have hlt : Module.finrank C P < 3 := by
      have := Submodule.finrank_lt hP
      simpa using this
    have heq : Submodule.span C (Set.range ![p1, p2]) = P :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hmem : ∀ p ∈ P, ∃ a b : C, p = a • p1 + b • p2 := by
      intro p hp
      rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, hc⟩ := hp
      refine ⟨c 0, c 1, ?_⟩
      rw [← hc, Fin.sum_univ_two]
      rfl
    obtain ⟨c, d, hcd⟩ := hmem _ (hClosed26 p1 hp1 p2 hp2)
    refine ⟨monoElt p1 p2, hq, fun p hp => ?_⟩
    obtain ⟨a, b, hab⟩ := hmem p hp
    refine ⟨a * d - b * c, ?_⟩
    conv_lhs => rw [hab, hcd]
    rw [bracket_linear_comb]

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem derivation_mulVec_constant (δ : Derivation C K K) (M : Matrix (Fin 3) (Fin 3) K) (q : Fin 3 → C) :
    (fun a => δ ((M *ᵥ fun j => algebraMap C K (q j)) a)) =
      M.map δ *ᵥ fun j => algebraMap C K (q j) := by
  funext a
  simp [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, mul_comm]

end TraceBoundedConjugatesInSet

end BracketOrbitTransfer

open BracketOrbitTransfer Matrix in
theorem substitution_invariance_holds (hLift46 : DerivationExistsTranscendental) (hDetFormula : FrameMatrixDetHalf) (hTangent6 : FrameMatrixDerivationFormula) (hClosedUnder2 : ConstantPartBracketClosed) : TraceBoundedConjugatesInSet := by
  intro C K _ _ _ _ _ _ ι _ t l s r IsDirectSumDecomposition hs hU i q
  classical
  by_contra hno
  push_neg at hno
  set P := (constantSolutions C t l s r).map (LinearMap.proj i)
  have hP : P ≠ ⊤ := by
    intro htop
    have : q ∈ P := by rw [htop]; trivial
    obtain ⟨h, hh, hhi⟩ := Submodule.mem_map.mp this
    exact hno h hh hhi
  have hMonoEltMem : ∀ p ∈ P, ∀ p' ∈ P, monoElt p p' ∈ P := by
    intro p hp p' hp'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨v, hWitness, rfl⟩ := Submodule.mem_map.mp hp'
    exact Submodule.mem_map.mpr ⟨bracketField u v, hClosedUnder2 C K ι t l s r IsDirectSumDecomposition hs u hu v hWitness, rfl⟩
  obtain ⟨q0, hqNe11, hnorm⟩ := exists_eigenvector_of_proper_subalgebra P hP hMonoEltMem
  set Q : Fin 3 → K := fun j => algebraMap C K (q0 j) with hQ
  have hEigen : ∀ v ∈ omegaSpan C t l s r, ∃ c : K, monoElt (v i) Q = c • Q := by
    intro v hWitness
    rw [hU] at hWitness
    induction hWitness using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hnorm (u i) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
      refine ⟨algebraMap C K c, ?_⟩
      show monoElt (fun j => algebraMap C K (u i j)) Q = _
      rw [hQ, bracket_algebraMap, hc]
      funext j
      simp
    | zero => exact ⟨0, by rw [Pi.zero_apply, zero_bracket, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx
      obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, by rw [Pi.add_apply, bracket_add_left, h1, h2, add_smul]⟩
    | smul a x _ hx =>
      obtain ⟨c1, h1⟩ := hx
      exact ⟨a * c1, by rw [Pi.smul_apply, bracket_smul_left, h1, smul_smul]⟩
  have hIndepSingleton : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.lTranscendental i)
  obtain ⟨ackermannBound2, _, hInvol, _, hLevel6, hImageEq22⟩ :=
    exists_derivation_dual hLift46 hs.fg {l i} hIndepSingleton (l i) rfl (hs.lNeZero i) (hs.lNeOne i)
  set δ := hInvol.restrictScalars C
  obtain ⟨c, hc⟩ := hEigen (omegaFamily t l s r δ) (Submodule.subset_span ⟨δ, rfl⟩)
  set M := frameMatrix2 (t i) (s i) (r i)
  set n := M *ᵥ Q
  have hDetUnit15 : IsUnit M.det := by
    rw [hDetFormula K (t i) (s i) (r i) (hs.s_ne_zero2 i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hnNe : n ≠ 0 := by
    intro h0
    apply hqNe11
    have : Q = 0 := by
      rw [← Matrix.one_mulVec Q, ← Matrix.nonsing_inv_mul _ hDetUnit15, ← Matrix.mulVec_mulVec]
      show M⁻¹ *ᵥ n = 0
      rw [h0, Matrix.mulVec_zero]
    funext j
    exact (algebraMap C K).injective (by rw [Pi.zero_apply, map_zero]; exact congrFun this j)
  have hdn : (fun a => hInvol (n a)) = CyclicIsogenyBounds.M.legendreConnectionMatrix (l i) *ᵥ n + c • n := by
    have e1 := derivation_mulVec_constant δ M q0
    have e2 := hTangent6 C K (t i) (l i) (s i) (r i) δ (hs.s_ne_zero2 i) (hs.lNeZero i) (hs.lNeOne i)
    have hDeltaOne : δ (l i) = 1 := hLevel6
    change (fun a => δ (n a)) = _
    rw [e1, e2, hDeltaOne, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      adMatrix_mulVec]
    have hω : omegaFamily t l s r δ i = omega (t i) (l i) (s i) (r i) δ := rfl
    rw [← hω, hc, Matrix.mulVec_smul]
  have hcol : ∀ a, CyclicIsogenyBounds.M.covariantDerivativeMatrix hInvol (l i) n a 1 = c * CyclicIsogenyBounds.M.covariantDerivativeMatrix hInvol (l i) n a 0 := by
    intro a
    show hInvol (n a) - hInvol (l i) * (CyclicIsogenyBounds.M.legendreConnectionMatrix (l i) *ᵥ n) a = c * n a
    rw [congrFun hdn a, hLevel6]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply CyclicIsogenyBounds.M.covariant_frame_det_ne_zero ackermannBound2 K (l i) hInvol (l i) hImageEq22 n hnNe
  rw [Matrix.det_fin_three, hcol 0, hcol 1, hcol 2]
  ring

end ModularFiniteness.S
