/- Reading edition
Proves regularity of forms is monotone in the coefficient set, then combines local ring
containment, properness and smoothness to establish the conductor statement.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2
open NumberField

private lemma regularOn_mono {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {s t : Set K} (h : s ⊆ t)
    {ω : ⋀[K]^g Ω[K⁄L]} (hω : RegularOn2 L s ω) : RegularOn2 L t ω := by
  obtain ⟨n, a, f, hm, rfl⟩ := hω
  exact ⟨n, a, f, fun j => ⟨h (hm j).1, fun i => h ((hm j).2 i)⟩, rfl⟩

public theorem neron_conductor_assembly : neronConductorAssembly := by
  intro hN hP hL hR L R _ _ _ _ _ _ S _ A 𝒩 hNCond g hg ω
  ext c
  constructor
  · intro hc O hO hLe46
    obtain ⟨z, hz⟩ : ∃ z, 𝒩.localSectionsAt z ⊆ O := by
      rcases hNCond with h | h
      · exact hN L R S A 𝒩 h O hO hLe46
      · exact hP L R S A 𝒩 h { O.toSubring with mem_or_inv_mem' := hO.1 } hLe46
    exact regularOn_mono hz (hc z)
  · intro hc z
    obtain ⟨O, hO, hOAux2, hLe46⟩ := hL L R S A 𝒩 z
    have h := hR L A.functionField2 g O (algebraMap L A.functionField2 c • ω) hg hO
      fun O' hOPrime hle => hc O' hOPrime fun r => hle (hLe46 r)
    rw [← hOAux2] at h
    exact h

end ArithmeticCore.AbelianHeights2.Neron2
