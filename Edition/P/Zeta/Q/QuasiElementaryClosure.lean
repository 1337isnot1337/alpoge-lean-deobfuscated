/- Reading edition
Shows the quasi-elementary property passes to subgroups and to surjective homomorphic
images of finite groups.
-/

module

public import P.Zeta.I.InducedCharacterPredicates

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module


theorem isQuasiElementary.subgroup2 {H : Type*} [Group H] [Finite H] (hH : isQuasiElementary H)
    (S : Subgroup H) : isQuasiElementary S := by
  obtain ⟨p, C, hp, hcyc, hN, hcop, k, hk⟩ := hH
  let f : C.subgroupOf S →* C := MonoidHom.mk' (fun x => ⟨((x : S) : H), x.2⟩) (fun a b => rfl)
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun y : C => (y : H)) h))
  haveI := hN
  have hdvd : C.relIndex S ∣ p ^ k := by
    rw [← hk]
    exact Subgroup.relIndex_dvd_index_of_normal (H := C) (K := S)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨p, C.subgroupOf S, hp, isCyclic_of_injective f hf, hN.subgroupOf S,
    Nat.Coprime.coprime_dvd_left (Subgroup.card_dvd_of_injective f hf) hcop, j, hj⟩

theorem isQuasiElementary.of_surjective2 {H Q : Type*} [Group H] [Group Q] [Finite H]
    (hH : isQuasiElementary H) (π : H →* Q) (hπ : Function.Surjective π) : isQuasiElementary Q := by
  obtain ⟨p, C, hp, hcyc, hN, hcop, k, hk⟩ := hH
  have hdvd : (C.map π).index ∣ p ^ k := by
    rw [← hk]
    exact Subgroup.index_map_dvd (H := C) hπ
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨p, C.map π, hp, isCyclic_of_surjective (π.subgroupMap C) (π.subgroupMap_surjective C),
    hN.map π hπ, Nat.Coprime.coprime_dvd_left (Subgroup.card_map_dvd (H := C) π) hcop, j, hj⟩

end ZetaTheory
