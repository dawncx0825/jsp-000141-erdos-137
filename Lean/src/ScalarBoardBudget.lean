import ScalarMarked

namespace Erdos137.Scalar.Sink.Cyclotomic
open Erdos137.Relative Setting NumberField Erdos137.Shift.Band Module
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r w : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hx : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {b : Prop} {p : (family hζ hm hx hF Y A hd).Table} {Q : Boards hζ hm hx hF Y Z}

set_option maxHeartbeats 1400000

theorem Display.dot (h : Display hζ hm hx hF Y A hd r w b p Q)
    (m : Clusters hζ) (t : ℝ) :
    (reset (Q m) t).dot (spanLines r (2*(r*w)) (Fintype.card ((family hζ hm hx hF Y A hd).J m))) = p m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hs⟩ := h m
  exact (hs t).2

theorem Display.tags (h : Display hζ hm hx hF Y A hd r w True p Q)
    (m : Clusters hζ) (t : ℝ) (l : ℕ) :
    let C := family hζ hm hx hF Y A hd
    ((reset (Q m) t).T l).tag = (C.slice m).chart.cell ∧
    ((reset (Q m) t).D l).tag = (C.slice m).chart.cell := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hs⟩ := h m
  exact (hs t).1.2.2.1 l trivial

theorem Display.no_edge (h : Display hζ hm hx hF Y A hd r w b p Q)
    (m : Clusters hζ) (t : ℝ) (l v k : ℕ) (s z : Fiber hζ hF m × Cell X)
    (hh : ((family hζ hm hx hF Y A hd).slice m).chart.touch s z) :
    ((reset (Q m) t).T l).sourceEdges v k (.inl s) (.inl z) = 0 ∧
    ((reset (Q m) t).D l).sink.edges v k (.inl s) (.inl z) = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hs⟩ := h m
  exact (hs t).1.no_edge l v k s z hh

variable (hζ hm hx hF Y A hd)

theorem marked_boards (r w Z : ℕ) (hz : 32*(r*w) ≤ Z) :
    let C := family hζ hm hx hF Y A hd
    ∃ Q : Boards hζ hm hx hF Y Z, Display hζ hm hx hF Y A hd r w True (C.values r w) Q :=
  boards hζ hm hx hF Y A hd ((family hζ hm hx hF Y A hd).marked r w Z hz)

variable [IsTotallyReal F] [IsTotallyComplex E]

theorem board_budget (hX : 9 ≤ X) (ho : M%2=1) (r w Z : ℕ)
    (hr : 0 < r) (hz : 32*(r*w) ≤ Z) :
    let C := family hζ hm hx hF Y A hd
    let n := 2*(r*w)
    let d := (finrank F E:ℝ)
    ∃ Q : Boards hζ hm hx hF Y Z,
      Display hζ hm hx hF Y A hd r w True (C.values r w) Q ∧
      average C (C.values r w) ≤ 2*d*(n+1)*n^2*(Trace.profile X).A +
        index n/2*edgeVolume F E + Core.mesh r*(2*d)*index n := by
  intro C n d
  obtain ⟨T,hT⟩ := marked_boards hζ hm hx hF Y A hd r w Z hz
  exact ⟨T,hT,average_le C hF hX r w hr (compatible hζ hm hx hF Y A hd ho)⟩

theorem exchange_display (hX : 9 ≤ X) (ho : M%2=1) (r w Z : ℕ)
    (hr : 0 < r) (hz : 32*(r*w) ≤ Z) :
    let C := family hζ hm hx hF Y A hd
    let n := 2*(r*w)
    let d := (finrank F E:ℝ)
    ∃ p, C.Receipts r w Z p ∧ ∃ Q : Boards hζ hm hx hF Y Z,
      Display hζ hm hx hF Y A hd r w True p Q ∧
      average C p ≤ 2*d*(n+1)*n^2*(Trace.profile X).A +
        index n/2*edgeVolume F E + Core.mesh r*(2*d)*index n := by
  intro C n d
  exact ⟨C.values r w,C.receipts r w Z hz,board_budget hζ hm hx hF Y A hd hX ho r w Z hr hz⟩

end
end Erdos137.Scalar.Sink.Cyclotomic
