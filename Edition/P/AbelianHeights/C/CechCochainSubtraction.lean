/- Reading edition
Shows that support conditions and degree conditions on Laurent-valued Čech cochains are
preserved under subtraction and that the Čech differential is additive, then assembles the
Čech quotient exactness statement.
-/

module
public import P.AbelianHeights.S.SmallIndexCechStatements

public section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open GradedFreeComplex

variable {ι B : Type u} [CommRing B] {κ : Type*}

private theorem mem_support_sub {f g : LaurentRing ι B} {a : ι → ℤ}
    (ha : a ∈ (f - g).coeff.support) : a ∈ f.coeff.support ∨ a ∈ g.coeff.support := by
  classical
  exact Finset.mem_union.1 (Finsupp.support_sub ha)

private theorem IsCochainSupported.sub2 {n : ℕ} {c d : Finset ι → κ → LaurentRing ι B}
    (hc : IsCochainSupported n c) (hd : IsCochainSupported n d) : IsCochainSupported n (c - d) where
  card_eq J hIndexJ := by
    by_contra hn
    have hc0 : c J = 0 := by_contra fun h => hn (hc.card_eq J h)
    have hdJZero : d J = 0 := by_contra fun h => hn (hd.card_eq J h)
    exact hIndexJ (by simp [hc0, hdJZero])
  hLift38 J l a ha :=
    (mem_support_sub ha).elim (hc.hLift38 J l a) (hd.hLift38 J l a)

private theorem isCochainHomogeneous.sub2 [Fintype ι] {μ : κ → ℤ}
    {c d : Finset ι → κ → LaurentRing ι B} (hc : isCochainHomogeneous μ c)
    (hd : isCochainHomogeneous μ d) : isCochainHomogeneous μ (c - d) := fun J l a ha =>
  (mem_support_sub ha).elim (hc J l a) (hd J l a)

private theorem cechDiff_sub [LinearOrder ι] {M : Type*} [AddCommGroup M] (c d : Finset ι → M) :
    cechDiff (c - d) = cechDiff c - cechDiff d := by
  funext J
  simp [cechDiff, smul_sub, Finset.sum_sub_distrib]

theorem cech_exactness_assembly : DoubleComplexDescentAssemblySmall.{u} := by
  intro hSetup hdiff hact hcomm hlift hloc hExact ι B _ _ _ _ C q n m d₀ hn hex hOcticSplit c e hc hch he
    hce
  obtain ⟨e₁, he₁, hLiftSpec, hLiftSpec6⟩ := hlift ι B C q (n + 1) m e he
    (hce ▸ (hdiff ι B _ n (C.degreeShift q m) c).2 hch)
  have hDiffStep := hdiff ι B _ (n + 1) (C.degreeShift (q + 1) m) e₁
  obtain ⟨u, hu, huSpec, huEq⟩ : ∃ u, IsCochainSupported (n + 2) u ∧
      isCochainHomogeneous (C.degreeShift (q + 2) m) u ∧ C.resolutionDiff (q + 1) u = cechDiff e₁ := by
    by_cases hr : n + 2 ≤ Fintype.card ι
    · refine hloc ι B C q d₀ (hex hr) (n + 2) m _ (by omega) (hDiffStep.1 he₁) (hDiffStep.2 hLiftSpec) ?_
      rw [(hcomm ι B C q).1, hLiftSpec6, ← hce, hSetup]
    · refine ⟨0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
        fun J l a ha => by simp at ha, ?_⟩
      funext J
      by_contra hIndexJ
      have := (hDiffStep.1 he₁).card_eq J (Ne.symm (by simpa [resolutionDiff] using hIndexJ))
      have := J.card_le_univ
      omega
  obtain ⟨b', f', hb', hfSpec, -, -, hLiftEq9⟩ := hOcticSplit e₁ u he₁ hLiftSpec hu huEq.symm
  have hDiffZero : cechDiff (c - C.resolutionDiff q b') = 0 := by
    rw [cechDiff_sub, ← (hcomm ι B C q).1, hce, ← hLiftSpec6, hLiftEq9, (hcomm ι B C q).2.2,
      (hcomm ι B C q).2.1, add_sub_cancel_left]
  obtain ⟨b, hb, hbSpec, hbc⟩ := hExact ι B _ n (C.degreeShift q m) _
    (hc.sub2 ((hact ι B C q n m b').1 hb')) (hch.sub2 ((hact ι B C q n m b').2 hfSpec)) hDiffZero
    (fun h => by omega)
  exact ⟨b, b', hb, hbSpec, hb', hfSpec, by rw [hbc, sub_add_cancel]⟩

end ArithmeticCore.AbelianHeights2.AlgebraicTools
