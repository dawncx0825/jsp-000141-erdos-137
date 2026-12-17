import ScalarRowBalance
import ScalarBoardBudget

/- Only entries on genuine interactions are used in the archimedean
form. On those entries the dot product of the circuit inputs minus
the residual outputs is exactly the dot product of the receipts. -/
namespace Erdos137.Scalar.Sink
open Erdos137.Relative Setting NumberField Erdos137.Shift.Band Module Finset
open scoped Classical
noncomputable section

namespace Family
variable {G K M : Type} [Field K] {X : ℕ} (C : Family G K M X)

def Agree (p q : C.Table) : Prop :=
  ∀ m s z, (C.slice m).chart.touch s z → p m s z = q m s z

variable {C} {p q : C.Table}

theorem Agree.eval [Fintype G] (h : C.Agree p q) (σ : G → G) (hs : C.Compatible σ) :
    (Core.graph σ X).evaluate (C.joined p) = (Core.graph σ X).evaluate (C.joined q) := by
  have he (g : G) (b : Bool) (s t : Cell X) (x : Bool) :
      C.joined p (g,b,s) ((if x then g else σ g),b,t) =
      C.joined q (g,b,s) ((if x then g else σ g),b,t) := by
    obtain ⟨⟨m,j⟩,hi⟩ := C.labels.surjective (g,b)
    rw [C.agree] at hi
    have hz : ∃ k, (C.slice m).label k = ((if x then g else σ g),b) ∧
        (C.slice m).chart.touch (j,s) (k,t) := by
      cases x
      · obtain ⟨k,hk,hn⟩ := hs m j
        exact ⟨k,by simpa [hi] using hk,Or.inr hn⟩
      · exact ⟨j,hi,Or.inl rfl⟩
    obtain ⟨k,hk,ht⟩ := hz
    have ha : C.joined p ((C.slice m).slot (j,s)) ((C.slice m).slot (k,t)) =
        C.joined q ((C.slice m).slot (j,s)) ((C.slice m).slot (k,t)) := by
      rw [C.joined_apply,C.joined_apply,h m _ _ ht]
    simpa only [Slice.slot,hi,hk] using ha
  unfold Arch.evaluate Envelope.bill
  apply congrArg₂ (· - ·)
  · refine sum_congr rfl ?_
    rintro ⟨g,b,s⟩ _
    exact congrArg _ (he g b s s true)
  · refine sum_congr rfl ?_
    rintro ⟨x,g,b,s,t⟩ _
    exact congrArg _ (he g b s t x)

end Family

namespace Cyclotomic
variable {E F : Type} [Field E] [NumberField E] {M X Z r w : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hx : (X:ℝ) < M-1)
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : finrank ℚ F = 2)
  (Y : ℝ) (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)
  (Q : Boards hζ hm hx hF Y Z)

def live (r w v k : ℕ) (t : ℝ) : (family hζ hm hx hF Y A hd).Table :=
  fun m s z => (reset (Q m) t).material
    (spanLines r (2*(r*w)) (Fintype.card ((family hζ hm hx hF Y A hd).J m))) v k (.inl s) (.inl z)

variable {hζ hm hx hF Y A hd Q} {b : Prop} {p : (family hζ hm hx hF Y A hd).Table}

theorem Display.live_agree (h : Display hζ hm hx hF Y A hd r w b p Q)
    (v k : ℕ) (hv : 2*Z ≤ k*v) (t : ℝ) :
    (family hζ hm hx hF Y A hd).Agree (live hζ hm hx hF Y A hd Q r w v k t) p := by
  intro m s z hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,he⟩ := h m
  exact ((he t).1.material_core _ v k hv s z hs).trans (congrFun (congrFun (he t).2 s) z)

variable [IsTotallyReal F]

set_option maxHeartbeats 1200000 in
theorem Display.live_average (h : Display hζ hm hx hF Y A hd r w b p Q)
    (ho : M%2=1) (v k : ℕ) (hv : 2*Z ≤ k*v) (t : ℝ) :
    let C := family hζ hm hx hF Y A hd
    average C (live hζ hm hx hF Y A hd Q r w v k t) = average C p := by
  intro C
  unfold average
  refine congrArg (fun x : ℝ => x / finrank ℚ E) ?_
  refine sum_congr rfl fun φ _ => ?_
  exact congrArg ((φ.mult:ℝ) * ·) ((h.live_agree v k hv t).eval _
    (compatible hζ hm hx hF Y A hd ho φ.embedding))

end Cyclotomic
end
end Erdos137.Scalar.Sink
