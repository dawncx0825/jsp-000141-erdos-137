import PriceRouted

namespace Erdos137.Scalar.Frame
open Matrix Finset
open scoped Classical
noncomputable section
variable {E I J : Type} [Field E] [Fintype I] [LinearOrder J] {s : ℕ}
    (q : I → ℕ) (d : J → ℕ) (C : Matrix I J E)
    (u : Fin s → J) (hu : StrictMono u) (hd : Monotone (d ∘ u))

include hu hd in
theorem sharpen_row
    (h : ∀ i, 0 < d (u i) → ∃ x ∈ active E q (d (u i)), First (u i) (x ᵥ* C)) :
    ∀ i, 0 < d (u i) → ∃ x ∈ active E q (d (u i)), First (u i) (x ᵥ* C) ∧
      ∀ j, (x ᵥ* C) (u j) = if j = i then 1 else 0 := by
  intro i
  generalize hem : s-i.val = m
  induction m using Nat.strong_induction_on generalizing i with
  | h m ih =>
    intro hi
    obtain ⟨x,hx,hfirst⟩ := h i hi
    have hs (j : Fin s) (hj : i < j) :
        ∃ y ∈ active E q (d (u j)), First (u j) (y ᵥ* C) ∧
          ∀ a, (y ᵥ* C) (u a) = if a = j then 1 else 0 := by
      apply ih (s-j.val) (by omega) j rfl
      exact hi.trans_le (hd hj.le)
    choose! y hy he ht using hs
    let c (j : Fin s) := (x ᵥ* C) (u j)
    let z := ∑ j ∈ Ioi i, c j • y j
    have hz : z ∈ active E q (d (u i)) := by
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
      have hji := mem_Ioi.mp hj
      exact fun k hk => hy j hji k (hk.trans_le (hd hji.le))
    have eq (a : J) : ((x-z) ᵥ* C) a =
        (x ᵥ* C) a - ∑ j ∈ Ioi i, c j * ((y j ᵥ* C) a) := by
      rw [sub_vecMul,Pi.sub_apply]
      unfold z
      rw [sum_vecMul,Finset.sum_apply]
      simp only [smul_vecMul,Pi.smul_apply,smul_eq_mul]
    have earlier (a : J) (ha : a ≤ u i) : ((x-z) ᵥ* C) a = (x ᵥ* C) a := by
      rw [eq,sub_eq_self]
      exact sum_eq_zero fun j hj => mul_eq_zero_of_right _ ((he j (mem_Ioi.mp hj)).2 a
        (ha.trans_lt (hu (mem_Ioi.mp hj))))
    refine ⟨x-z,Submodule.sub_mem _ hx hz,⟨(earlier _ le_rfl).trans hfirst.1,
      fun a ha => (earlier a ha.le).trans (hfirst.2 a ha)⟩,?_⟩
    intro j
    rcases lt_trichotomy j i with hj|rfl|hj
    · rw [ite_eq_right hj.ne,earlier _ (hu hj).le,hfirst.2 _ (hu hj)]
    · rw [ite_eq_left rfl,earlier _ le_rfl,hfirst.1]
    rw [ite_eq_right hj.ne',eq,sum_eq_single_of_mem j (mem_Ioi.mpr hj)]
    · rw [ht j hj j,ite_eq_left rfl,mul_one];exact sub_self _
    intro a ha hne
    rw [ht a (mem_Ioi.mp ha) j,ite_eq_right (Ne.symm hne),mul_zero]

variable [Fintype J] (x : J → I → E) (f : ℕ → E)

include hu hd in
theorem sharpen
    (_hz : ∀ j, d j = 0 → x j = 0)
    (hf : ∀ j, 0 < d j → First j (x j ᵥ* C))
    (hc : ∀ b, 0 < b → ExactCut q d b C (fun i => x i.val) (f b)) :
    ∃ y : J → I → E, (∀ j, d j = 0 → y j = 0) ∧
      (∀ j, 0 < d j → First j (y j ᵥ* C)) ∧
      (∀ i, 0 < d (u i) → ∀ a, (y (u i) ᵥ* C) (u a) = if a = i then 1 else 0) ∧
      ∀ b, 0 < b → ExactCut q d b C (fun i => y i.val) (f b) := by
  have ha (j) (hj : 0 < d j) : x j ∈ active E q (d j) :=
    (hc _ hj).1.1 ⟨j,le_rfl⟩
  choose! z h₁ h₂ h₃ using sharpen_row q d C u hu hd (fun i hi => ⟨x (u i),ha _ hi,hf _ hi⟩)
  let y (j : J) := if d j = 0 then 0 else if e : ∃ i, u i = j then z e.choose else x j
  have hy (a : Fin s) (h : 0 < d (u a)) : y (u a) = z a := by
    have he : ∃ i, u i = u a := ⟨a,rfl⟩
    unfold y
    rw [ite_eq_right h.ne',dite_eq_left he,hu.injective he.choose_spec]
  have hpair (j) (hj : 0 < d j) : y j ∈ active E q (d j) ∧ First j (y j ᵥ* C) := by
    by_cases e : ∃ i, u i = j
    · obtain ⟨a,rfl⟩ := e
      rw [hy a hj]
      exact ⟨h₁ _ hj,h₂ _ hj⟩
    rw [show y j = x j from by simp only [y,ite_eq_right hj.ne',dite_eq_right e]]
    exact ⟨ha j hj,hf j hj⟩
  refine ⟨y,fun j hj => ite_eq_left hj,fun j hj => (hpair j hj).2,?_,?_⟩
  · intro i hi
    rw [hy i hi]
    exact h₃ i hi
  intro b hb
  obtain ⟨cx,e,hx⟩ := hc b hb
  have cy : Cutting q d b C (fun i => y i.val) := by
    refine ⟨?_,?_⟩
    · exact fun i a hu => (hpair _ (hb.trans_le i.property)).1 a (hu.trans_le i.property)
    intro i j hj
    have hy' := (hpair _ (hb.trans_le i.property)).2
    change Signed ((y i.val ᵥ* C) j) _
    rcases hj.eq_or_lt with h|h
    · rw [ite_eq_left h,h]; exact Or.inl hy'.1
    · rw [ite_eq_right h.ne]; exact Or.inl (hy'.2 _ h)
  exact ⟨cy,e,(cut_det_sq e cy cx).trans hx⟩

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.sharpen
