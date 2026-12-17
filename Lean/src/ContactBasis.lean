import ContactMinor

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Finset
noncomputable section

/-- A pair of columns over the prism. -/
structure Columns (R : Type) where
  a : R
  b : R
  c : R
  d : R

namespace Columns
variable {R : Type} [CommRing R] (M : Columns R)

def det := M.a*M.d - M.b*M.c

def spans (x y : R) := ∃ s t, x = M.a*s+M.b*t ∧ y = M.c*s+M.d*t

def swap : Columns R := ⟨M.b,-M.a,M.d,-M.c⟩
def slide (z : R) : Columns R := ⟨M.a,M.b-M.a*z,M.c,M.d-M.c*z⟩
def raise (e : R) : Columns R := ⟨e*M.a,M.b,e*M.c,M.d⟩

theorem det_swap : M.swap.det = M.det := by simp only [det,swap]; ring
theorem det_slide (z : R) : (M.slide z).det = M.det := by simp only [det,slide]; ring
theorem det_raise (e : R) : (M.raise e).det = e*M.det := by simp only [det,raise]; ring

theorem spans_swap (x y : R) : M.swap.spans x y ↔ M.spans x y := by
  simp only [spans,swap]
  constructor
  · rintro ⟨s,t,rfl,rfl⟩
    exact ⟨-t,s,by ring,by ring⟩
  · rintro ⟨s,t,rfl,rfl⟩
    exact ⟨t,-s,by ring,by ring⟩

theorem spans_slide (z x y : R) : (M.slide z).spans x y ↔ M.spans x y := by
  simp only [spans,slide]
  constructor
  · rintro ⟨s,t,rfl,rfl⟩
    exact ⟨s-z*t,t,by ring,by ring⟩
  · rintro ⟨s,t,rfl,rfl⟩
    exact ⟨s+z*t,t,by ring,by ring⟩

end Columns

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] (Q : Prism p E)
  (i : Slot p E)

structure Prepared (U V : Q.R) (j : ℕ) (M : Columns Q.R) where
  a : Q.R
  b : Q.R
  left : U*M.a + V*M.c = Q.eta i^j * a
  right : U*M.b + V*M.d = Q.eta i^j * b
  live : Q.ev i a ≠ 0
  gone : Q.ev i b = 0

variable {Q i} {U V : Q.R} {j : ℕ} {M : Columns Q.R}

theorem Prepared.det_eq (H : Prepared Q i U V j M) {t : Q.R}
    (ht : M.det = Q.eta i^j*t) : H.a*M.d - H.b*M.c = U*t := by
  apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem (Q.eta_regular i) j)).mp
  rw [mul_sub, ← mul_assoc, ← mul_assoc _ H.b, ← H.left, ← H.right,
    mul_left_comm _ U, ← ht]
  unfold Columns.det
  ring

theorem Prepared.kernel (H : Prepared Q i U V j M) (x y : Q.R) :
    (M.raise (Q.eta i)).spans x y ↔ M.spans x y ∧ Q.eta i^(j+1) ∣ U*x + V*y := by
  have eq (s t : Q.R) :
      U*(M.a*s+M.b*t) + V*(M.c*s+M.d*t) = Q.eta i^j * (H.a*s+H.b*t) := by
    linear_combination s*H.left + t*H.right
  have hd (s t : Q.R) : Q.eta i^(j+1) ∣ U*(M.a*s+M.b*t) + V*(M.c*s+M.d*t) ↔ Q.eta i ∣ s := by
    rw [eq,pow_succ]
    have hh : ∀ a b, Q.eta i^j*a ∣ Q.eta i^j*b ↔ a ∣ b := by
      intro a b
      constructor
      · rintro ⟨z,hz⟩
        rw [mul_assoc] at hz
        exact ⟨z,(mul_cancel_left_mem_nonZeroDivisors (pow_mem (Q.eta_regular i) j)).mp hz⟩
      exact mul_dvd_mul_left _
    rw [hh,← Q.ker,← Q.ker,map_add,map_mul,map_mul,H.gone,zero_mul,add_zero]
    simp [H.live]
  constructor
  · rintro ⟨s,t,rfl,rfl⟩
    simp only [Columns.raise,mul_assoc]
    rw [show Q.eta i * (M.a*s) = M.a*(Q.eta i*s) by ring,
        show Q.eta i * (M.c*s) = M.c*(Q.eta i*s) by ring]
    exact ⟨⟨_,_,rfl,rfl⟩,(hd _ _).mpr (dvd_mul_right _ _)⟩
  · rintro ⟨⟨s,t,rfl,rfl⟩,hs⟩
    obtain ⟨z,rfl⟩ := (hd s t).mp hs
    exact ⟨z,t,by simp only [Columns.raise]; ring,by simp only [Columns.raise]; ring⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.Prepared.kernel

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Finset
noncomputable section
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] (Q : Prism p E)
  (i : Slot p E) (U V : Q.R) (j : ℕ) (M : Columns Q.R)

private theorem prepareOrdered (a b : Q.R)
    (ha : U*M.a + V*M.c = Q.eta i^j*a)
    (hb : U*M.b + V*M.d = Q.eta i^j*b)
    (hna : Q.ev i a ≠ 0) (h : ‖Q.ev i b‖ ≤ ‖Q.ev i a‖) :
    ∃ N : Columns Q.R, N.det = M.det ∧ (∀ x y, N.spans x y ↔ M.spans x y) ∧
      Nonempty (Prepared Q i U V j N) := by
  let z := Q.teich i.1 (Q.ev i b / Q.ev i a)
  have hz : Q.ev i z = Q.ev i b / Q.ev i a := Q.ev_teich i.1 i.2 _
    (by rw [norm_div,div_le_one (norm_pos_iff.mpr hna)]; exact h)
  refine ⟨M.slide z,M.det_slide z,M.spans_slide z,⟨⟨a,b-a*z,ha,?_,hna,?_⟩⟩⟩
  · simp only [Columns.slide]
    linear_combination hb - z*ha
  · rw [map_sub,map_mul,hz,mul_div_cancel₀ _ hna,sub_self]

theorem prepare {t : Q.R} (ht : M.det = Q.eta i^j*t)
    (hu : Q.ev i U ≠ 0) (hn : Q.ev i t ≠ 0)
    (ha : Q.eta i^j ∣ U*M.a + V*M.c)
    (hb : Q.eta i^j ∣ U*M.b + V*M.d) :
    ∃ N : Columns Q.R, N.det = M.det ∧ (∀ x y, N.spans x y ↔ M.spans x y) ∧
      Nonempty (Prepared Q i U V j N) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hnz : Q.ev i a ≠ 0 ∨ Q.ev i b ≠ 0 := by
    have he : a*M.d-b*M.c = U*t := by
      apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem (Q.eta_regular i) j)).mp
      rw [mul_sub,← mul_assoc,← mul_assoc _ b,← ha,← hb,mul_left_comm _ U,← ht]
      unfold Columns.det
      ring
    by_contra! hz
    apply mul_ne_zero hu hn
    rw [← map_mul,← he,map_sub,map_mul,map_mul,hz.1,hz.2,zero_mul,zero_mul,sub_self]
  rcases le_total ‖Q.ev i b‖ ‖Q.ev i a‖ with h|h
  · refine prepareOrdered Q i U V j M a b ha hb ?_ h
    exact hnz.elim id (fun h' => norm_pos_iff.mp ((norm_pos_iff.mpr h').trans_le h))
  · have ha' : U*M.swap.b + V*M.swap.d = Q.eta i^j * (-a) := by
      simp only [Columns.swap,mul_neg,← neg_add,ha]
    have hn' : Q.ev i b ≠ 0 :=
      hnz.elim (fun h' => norm_pos_iff.mp ((norm_pos_iff.mpr h').trans_le h)) id
    obtain ⟨N,hN,hspan,hP⟩ := prepareOrdered Q i U V j M.swap b (-a) hb ha' hn'
      (by simpa using h)
    exact ⟨N,hN.trans M.det_swap,fun x y => (hspan x y).trans (M.spans_swap x y),hP⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.prepare
