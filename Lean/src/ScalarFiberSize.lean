import ScalarRule

/- No disjointness of the two subextensions is used in this upper
bound. On each side an automorphism is determined by its restriction
to the original field, because its image on the root is prescribed. -/
namespace Erdos137.Scalar.Sink

open NumberField Erdos137.Relative Module Finset
open scoped Classical
noncomputable section

theorem Family.sum_classes {G K M : Type} [Field K] [Fintype M] [Fintype G]
    {X : ℕ} (A : Family G K M X) :
    ∑ m, Fintype.card (A.J m) = 2*Fintype.card G := by
  rw [← Fintype.card_sigma,Fintype.card_congr A.labels,Fintype.card_prod,Fintype.card_bool,mul_comm]

namespace Cyclotomic
variable {E F : Type} [Field E] [NumberField E] {M : ℕ} [NeZero M] {ζ : E}
    (hζ : IsPrimitiveRoot ζ M) [Field F] [NumberField F] [Algebra F E]
    [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
    (K : Type) [Field K] [NumberField K] [Algebra K E]

omit [IsGalois ℚ E] [NumberField K] in
theorem determined (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (g k : Gal(E/ℚ)) (hz : g ζ = k ζ)
    (he : ∀ x : K, g (algebraMap K E x) = k (algebraMap K E x)) : g = k := by
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ IntermediateField.adjoin K ({ζ} : Set E) := by rw [hg]; trivial
  refine IntermediateField.adjoin_induction K (p := fun x _ => g x = k x)
    ?_ he ?_ ?_ ?_ hx
  · rintro _ rfl
    exact hz
  · intro a b _ _ ha hb
    simp [map_add,ha,hb]
  · intro a _ ha
    simp [map_inv₀,ha]
  · intro a b _ _ ha hb
    simp [map_mul,ha,hb]

theorem fiber_size (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (m : Clusters hζ) : Fintype.card (Fiber hζ hF m) ≤ 2*finrank ℚ K := by
  let act := fun j : Fiber hζ hF m => baseEquiv hF j.val
  let label := fun j : Fiber hζ hF m =>
    (side hζ (act j),(act j).toAlgHom.comp (IsScalarTower.toAlgHom ℚ K E))
  have inj : Function.Injective label := by
    intro i j he
    have hs := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    have orient (l : Fiber hζ hF m) :
        (if side hζ (act l) then m.val else -m.val) = hζ.autToPow ℚ (act l) := by
      rw [← l.property]
      change (if side hζ (act l) then repr hζ (act l) else -repr hζ (act l)) = _
      cases hb : side hζ (act l) <;> simp [repr,hb]
    have hu : hζ.autToPow ℚ (act i) = hζ.autToPow ℚ (act j) := by
      change side hζ (act i) = side hζ (act j) at hs
      rw [← orient,← orient,hs]
    have hroot : act i ζ = act j ζ := by
      rw [← hζ.autToPow_spec ℚ,← hζ.autToPow_spec ℚ,hu]
    have h := determined K hg (act i) (act j) hroot (fun x => DFunLike.congr_fun hr x)
    exact Subtype.ext ((baseEquiv hF).injective h)
  have h := Nat.card_le_card_of_injective label inj
  rw [Nat.card_eq_fintype_card (α := Fiber hζ hF m),Nat.card_prod,
    Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at h
  exact h.trans (Nat.mul_le_mul_left 2 (card_algHom_le_finrank ℚ K E))

variable {X : ℕ} (hm : M.Prime) (hx : (X:ℝ) < M-1)
    (Y : ℝ) (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)

theorem cluster_sizes (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) :
    let C := family hζ hm hx hF Y A hd
    (∑ m, Fintype.card (C.J m)) = finrank ℚ E ∧
      ∀ m, 1 ≤ Fintype.card (C.J m) ∧ Fintype.card (C.J m) ≤ 2*finrank ℚ K := by
  intro C
  constructor
  · rw [Family.sum_classes,selected_count hF]
  · intro m
    let e : C.J m ≃ Fiber hζ hF m := Equiv.refl _
    rw [Fintype.card_congr e]
    refine ⟨?_,fiber_size hζ hF K hg m⟩
    obtain ⟨g,hg'⟩ := m.property
    obtain ⟨j,hj⟩ := (baseEquiv hF).surjective g
    have h : owner hζ (baseEquiv hF j) = m := by
      rw [hj]
      exact Subtype.ext hg'
    exact Fintype.card_pos_iff.mpr ⟨(⟨j,h⟩ : Fiber hζ hF m)⟩

end Cyclotomic
end
end Erdos137.Scalar.Sink
