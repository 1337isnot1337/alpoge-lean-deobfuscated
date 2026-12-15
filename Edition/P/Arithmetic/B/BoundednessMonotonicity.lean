/- Reading edition
Proves that polynomial boundedness, quotient size, exceptionality, form boundedness, and
Gaussian rank conditions remain true when the size parameter is increased.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.HeightBoundSpecialization

open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

theorem bounded_mono156 {σ : Type} {g g' : ℕ} (h : g ≤ g') {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) :
    Bounded2 g' p := by
  exact ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem quot_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, hNonzero, heq⟩ := hx
  exact ⟨a, b, bounded_mono156 h ha, bounded_mono156 h hb, hNonzero, heq⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bounded_mono156 h hb, hz⟩

theorem forms_bounded_mono2 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : FormsBounded2 g P T m k f) : FormsBounded2 g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hsize, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => exceptional_mono h (halg b), fun j => bounded_mono156 h (hg j)⟩,
    hsize.trans h, fun i => quot_of_size_mono h (hq i)⟩

theorem has_bounded_gaussian_witness_mono2 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : HasBoundedGaussianWitness g P m k f) : HasBoundedGaussianWitness g' P m k f := by
  obtain ⟨t, ht, u, hu, hframe⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => quot_of_size_mono h (hu l), hframe⟩

end ArithmeticCore.EffectiveHeights.HeightBoundSpecialization
