import ScalarCross

/- Complete comparison cost of a scalar source. For a mixed edge it
is at most 4 Z times the exterior value of the largest extension.
This bound does not grow with the number of sink steps. -/
namespace Erdos137.Scalar.Sink.Request
noncomputable section
variable {S J X : Type} (R : Request S J X)

def sourceEdges (w k : ℕ) (s z : S ⊕ X) :=
  edge R.coreZ R.highPacket s z + edge R.carry R.lowPacket s z +
    R.first.edges w k s z + R.second.edges w k s z

private theorem sign_pair {a b c d z : ℕ} (p q : Bool)
    (h : b ≤ a) (h' : d ≤ c) (hc : a ≤ z) (hc' : c ≤ z)
    (hp : b < a → d < c → p = q) :
    cross a (b + if p ∧ b < a then z else 0)
      c (d + if q ∧ d < c then z else 0) = 0 := by
  apply cross_zero
  by_cases h1 : p ∧ b < a
  · by_cases h2 : q ∧ d < c
    · simp only [ite_eq_left h1,ite_eq_left h2]; omega
    · have hh : ¬d<c := fun h => h2 ⟨(hp h1.2 h).symm.trans h1.1,h⟩
      simp only [ite_eq_left h1,ite_eq_right h2]; omega
  · by_cases h2 : q ∧ d < c
    · have hh : ¬b<a := fun h => h1 ⟨(hp h h2.2).trans h2.1,h⟩
      simp only [ite_eq_right h1,ite_eq_left h2]; omega
    · simp only [ite_eq_right h1,ite_eq_right h2]; omega

theorem source_core (w k : ℕ) (s z : S) (hc : R.sink.Match s z) :
    R.sourceEdges w k (.inl s) (.inl z) = 0 := by
  have h1 : edge R.coreZ R.highPacket (.inl s) (.inl z) = 0 :=
    cross_zero (.inr ⟨R.cap (R.tag s),R.cap (R.tag z)⟩)
  have h2 : edge R.carry R.lowPacket (.inl s) (.inl z) = 0 :=
    sign_pair _ _ (R.le (R.tag s)) (R.le (R.tag z)) (R.cap _) (R.cap _) hc
  have h3 : R.second.Match s z := by
    have he (x : S) : R.second.b (R.tag x) < R.second.a (R.tag x) →
        R.L (R.tag x) < R.H (R.tag x) := by
      simp only [second]
      split <;> omega
    exact fun h l => hc (he _ h) (he _ l)
  rw [sourceEdges,h1,h2,R.first.core_zero w k s z (fun _ _ => rfl),R.second.core_zero w k s z h3]

theorem source_exterior (w k : ℕ) (x y : X) :
    R.sourceEdges w k (.inr x) (.inr y) = 0 := by
  have h1 : edge R.coreZ R.highPacket (.inr x) (.inr y) = 0 :=
    cross_zero (.inl ⟨Nat.zero_le _,Nat.zero_le _⟩)
  have h2 : edge R.carry R.lowPacket (.inr x) (.inr y) = 0 :=
    cross_zero (.inl ⟨Nat.zero_le _,Nat.zero_le _⟩)
  rw [sourceEdges,h1,h2,R.first.out_zero,R.second.out_zero]

def exteriorMax (x : X) := R.D (fun _ => 2*R.Z) x

theorem source_mixed (w k : ℕ) (s : S) (x : X) :
    R.sourceEdges w k (.inl s) (.inr x) ≤ 4*(R.Z * R.exteriorMax x) := by
  have hh : R.H ≤ fun _ => 2*R.Z := fun j => (R.cap j).trans (show R.Z ≤ 2*R.Z by omega)
  have h1 : edge R.coreZ R.highPacket (.inl s) (.inr x) ≤ R.Z * R.exteriorMax x := by
    change cross R.Z (R.H (R.tag s)) 0 (R.D R.H x) ≤ _
    simp only [cross,Nat.zero_sub,mul_zero,add_zero,Nat.sub_zero]
    exact Nat.mul_le_mul (Nat.sub_le ..) (R.mono hh x)
  have h2 : edge R.carry R.lowPacket (.inl s) (.inr x) ≤ R.Z * R.exteriorMax x := by
    change cross (R.H (R.tag s)) (R.L (R.tag s)+R.mark s) 0 (R.D R.L x) ≤ _
    simp only [cross,Nat.zero_sub,mul_zero,add_zero,Nat.sub_zero]
    exact Nat.mul_le_mul ((Nat.sub_le ..).trans (R.cap _)) (R.mono (R.le.trans hh) x)
  have h3 : R.first.edges w k (.inl s) (.inr x) ≤ R.Z * R.exteriorMax x :=
    (R.first.mixed w k s x).trans (Nat.mul_le_mul (Nat.sub_le ..)
      (R.mono (show R.first.a ≤ fun _ => 2*R.Z from fun _ => by change R.Z ≤ 2*R.Z; omega) x))
  have h4 : R.second.edges w k (.inl s) (.inr x) ≤ R.Z * R.exteriorMax x := by
    refine (R.second.mixed w k s x).trans (Nat.mul_le_mul ?_ (R.mono R.cap_second x))
    simp only [second]
    have hm := R.cap (R.tag s)
    split <;> omega
  unfold sourceEdges
  omega

theorem sink_mixed (w k : ℕ) (s : S) (x : X) :
    R.sink.edges w k (.inl s) (.inr x) ≤ R.Z * R.exteriorMax x :=
  (R.sink.mixed w k s x).trans
    (Nat.mul_le_mul ((Nat.sub_le ..).trans (R.cap (R.tag s)))
      (R.mono (show R.H ≤ fun _ => 2*R.Z from fun j => (R.cap j).trans (show R.Z ≤ 2*R.Z by omega)) x))

end
end Erdos137.Scalar.Sink.Request
