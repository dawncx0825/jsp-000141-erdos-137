import ScalarLeadList

/- The fresh coordinate can be above or below the active level.
The two possible permutations of input coordinates are the same
for an increase and for a decrease. -/
namespace Erdos137.Scalar.Chain
open Module LinearMap
noncomputable section
variable {K V S : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A : Chain K V S} {s : S} {fs gs cs ds : List (A.U →ₗ[K] V)}
    {c : A.U →ₗ[K] V} {xs : List (S → Submodule K V)}
    (hfs : Route A.input ⊤ A.P fs xs) (hc : fs.length = cs.length)
    (P : Module.End K (A.input s)) (hP : LinearMap.det P ^ 2 = 1)
    (lead : ∀ x, Leads (vals fs (P x).val ++ A.read (P x).val :: vals gs (P x).val)
      (vals cs x.val ++ c x.val :: vals ds x.val))

def couple (up : Bool) (v w : V) (zs : List V) : List V :=
  if up then (v+w)::w::zs else (v-w)::v::zs

include hc hP lead hfs in
theorem new_high (M : Submodule K V) (hm : A.output s ≤ M) (up : Bool) :
    ∃ D : Module.End K (A.input s × M), LinearMap.det D ^ 2 = 1 ∧
      ∀ x : A.input s × M, let z := D x
        Leads (vals fs z.1.val ++ couple up (A.read z.1.val) z.2.val (vals gs z.1.val))
          (vals cs x.1.val ++ x.2.val :: c x.1.val :: vals ds x.1.val) := by
  obtain ⟨T,hT⟩ := A.drop_aux s M hm
  let G := if up then -T else T
  refine ⟨_,unit_y P hP G,?_⟩
  rintro ⟨x,y⟩
  have hl := (lead x).cut (by simpa [vals] using hc)
  refine hl.1.join ?_
  intro hz
  have h := hl.2 hz
  rw [Leads] at h
  have he := hT (P x) ((hfs.kernel _ Submodule.mem_top).mp ((vals_zero _ _).mp hz))
  change Leads (couple up (A.read (P x).val) ((G (P x)+y : M):V) (vals gs (P x).val))
    (y.val :: c x.val :: vals ds x.val)
  cases up
  · simp only [couple,G,Bool.false_eq_true,ite_false,Submodule.coe_add,he,
      sub_add_cancel_left,Leads]
    exact ⟨Or.inr rfl,fun _ => h⟩
  · simp only [couple,G,ite_true,LinearMap.neg_apply,Submodule.coe_add,Submodule.coe_neg,he,
      add_neg_cancel_left,Leads]
    refine ⟨Or.inl rfl,fun hy => ?_⟩
    rw [hy,add_zero]
    exact ⟨h.1.neg,fun hx => h.2 (neg_eq_zero.mp hx)⟩

include hc hP lead hfs in
theorem old_high (M : Submodule K V) (hm : M ≤ A.output s) (up : Bool) :
    ∃ D : Module.End K (A.input s × M), LinearMap.det D ^ 2 = 1 ∧
      ∀ x : A.input s × M, let z := D x
        Leads (vals fs z.1.val ++ couple up (A.read z.1.val) z.2.val (vals gs z.1.val))
          (vals cs x.1.val ++ c x.1.val :: x.2.val :: vals ds x.1.val) := by
  obtain ⟨T,hT⟩ := A.lift_aux s M hm
  let G := if up then -T else T
  refine ⟨_,unit_x P hP G,?_⟩
  rintro ⟨x,y⟩
  have hl := (lead x).cut (by simpa [vals] using hc)
  have hh : (G y).val ∈ A.P := by
    unfold G
    split
    · exact A.P.neg_mem (hT y).1
    · exact (hT y).1
  change Leads (vals fs ((P x).val + (G y).val) ++
    couple up (A.read ((P x).val + (G y).val)) y.val (vals gs ((P x).val + (G y).val)))
    (vals cs x.val ++ c x.val :: y.val :: vals ds x.val)
  rw [vals_add _ ((hfs.kernel _ Submodule.mem_top).mpr hh),map_add]
  refine hl.1.join ?_
  intro hz
  have h := hl.2 hz
  rw [Leads] at h
  have tail (hx : A.read (P x).val = 0) (hy : y.val = 0) :
      Leads (vals gs ((P x).val + (G y).val)) (vals ds x.val) := by
    rw [show y = 0 from Subtype.ext hy,map_zero,Submodule.coe_zero,add_zero]
    exact h.2 hx
  cases up
  · rw [show G = T from rfl,(hT y).2]
    simp only [couple,Bool.false_eq_true,ite_false,add_sub_cancel_right,Leads]
    refine ⟨h.1,fun hx => ?_⟩
    rw [hx,zero_add]
    exact ⟨Or.inl rfl,tail hx⟩
  · rw [show G = -T from rfl,LinearMap.neg_apply,Submodule.coe_neg,map_neg,(hT y).2]
    simp only [couple,ite_true,neg_add_cancel_right,Leads]
    exact ⟨h.1,fun hx => ⟨Or.inl rfl,tail hx⟩⟩

end
end Erdos137.Scalar.Chain
