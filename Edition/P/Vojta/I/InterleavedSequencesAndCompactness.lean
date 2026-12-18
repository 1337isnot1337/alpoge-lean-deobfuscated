/- Reading edition
Shows that row mixing equals even and odd interleaving of two sequences, that code
evaluation commutes with ring homomorphisms and with interleaving, and uses this to
prove compactness for systems of polynomial codes over ℂ. SignedPolynomialCode holds a
polynomial code, not a search procedure. Auxiliary31, interleave3, and interleave6
carry archive suffixes.
-/

import P.Vojta.C.ComplexDefinabilityInterfaceStatements
noncomputable section
namespace ArithmeticCore.Vojta
namespace Auxiliary31
open MvPolynomial V.SchemeSetting2 SearchHeights2

def interleave3 {R : Type} (x y : ℕ → R) (i : ℕ) : R := if i % 2 = 0 then x (i / 2) else y (i / 2)

theorem mixRows_eq_interleave (x y : ℕ → ℂ) : interleave6 x y = interleave3 x y := rfl

theorem val_map_ringHom {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : SignedPolynomialCode) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold SignedPolynomialCode.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem map_interleave {R S : Type} (f : R → S) (x y : ℕ → R) :
    (fun i => f (interleave3 x y i)) = interleave3 (fun i => f (x i)) (fun i => f (y i)) := by
  funext i; unfold interleave3; split_ifs <;> rfl

end Auxiliary31
open MvPolynomial V.SchemeSetting2 SearchHeights2 Auxiliary31

theorem compactness_of_inputs : CompactnessStatement := by
  intro _ hIdeal E hE
  let gen : ℕ → SignedPolynomialCode → MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ := fun i c =>
    c.val (interleave3 (fun j => X (Sum.inl j)) fun j => X (Sum.inr (i, j)))
  let S : ℕ → Set (MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ) := fun N => {p | ∃ i ≤ N, ∃ c ∈ E i, p = gen i c}
  have hS : Monotone fun N => Ideal.span (S N) := fun N N' h =>
    Ideal.span_mono fun p ⟨i, hi, c, hc, e⟩ => ⟨i, hi.trans h, c, hc, e⟩
  have hN : ∀ N, Ideal.span (S N) ≠ ⊤ := by
    intro N htop
    obtain ⟨x, hx⟩ := hE N
    let y : ℕ → ℕ → ℂ := fun i => if h : i ≤ N then (hx i h).choose else 0
    let pt : ℕ ⊕ ℕ × ℕ → ℂ := Sum.elim x fun p => y p.1 p.2
    have hle : Ideal.span (S N) ≤ RingHom.ker (aeval pt : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ →ₐ[ℚ] ℂ) := by
      rw [Ideal.span_le]
      rintro p ⟨i, hi, c, hc, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, gen]
      rw [← val_map_ringHom (aeval (R := ℚ) pt), map_interleave]
      simp only [aeval_X, Sum.elim_inl, Sum.elim_inr, pt, y, dite_eq_left hi]
      exact (hx i hi).choose_spec c hc
    have h1 := hle (htop ▸ Submodule.mem_top : (1 : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ) ∈ Ideal.span (S N))
    simp at h1
  have hI : Ideal.span (⋃ N, S N) ≠ ⊤ := by
    rw [Ideal.span_iUnion]
    intro h
    have h1 : (1 : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ) ∈ ⨆ N, Ideal.span (S N) := h ▸ Submodule.mem_top
    rw [Submodule.mem_iSup_of_directed _ hS.directed_le] at h1
    obtain ⟨N, hN1⟩ := h1
    exact hN N ((Ideal.eq_top_iff_one _).mpr hN1)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hI
  let _ := Ideal.Quotient.field M
  have : CharZero (MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ ⧸ M) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  let quotGen : ℕ ⊕ ℕ × ℕ → MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ ⧸ M := fun j => Ideal.Quotient.mk M (X j)
  obtain ⟨x', hx'⟩ := hIdeal.embed (ℕ ⊕ ℕ × ℕ) _ quotGen
  refine ⟨fun j => x' (Sum.inl j), fun i => ⟨fun j => x' (Sum.inr (i, j)), fun c hc => ?_⟩⟩
  let p : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℤ := c.val (interleave3 (fun j => X (Sum.inl j)) fun j => X (Sum.inr (i, j)))
  have e1 : aeval quotGen p = Ideal.Quotient.mk M (gen i c) := by
    simp only [p, gen]
    rw [← val_map_ringHom (aeval (R := ℤ) quotGen), ← val_map_ringHom (Ideal.Quotient.mk M), map_interleave, map_interleave]
    simp only [aeval_X, quotGen]
  have h1 : aeval quotGen p = 0 := by
    rw [e1, Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span (Set.mem_iUnion.mpr ⟨i, i, le_rfl, c, hc, rfl⟩))
  have h2 := (hx' p).mp h1
  simp only [p] at h2
  rw [← val_map_ringHom (aeval (R := ℤ) x'), map_interleave] at h2
  simpa only [aeval_X, mixRows_eq_interleave] using h2

end ArithmeticCore.Vojta
