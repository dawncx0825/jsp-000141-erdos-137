import ScalarReset

/- The row-aligned physical schedules of all clusters. Their matrices,
routes, marks and pairwise dot products work at every common cutoff. -/
namespace Erdos137.Scalar.Sink
open Erdos137.Relative Setting NumberField Erdos137.Shift.Band
open scoped Classical
noncomputable section

namespace Family
variable {G K M : Type} [Field K] {X : ℕ} (F : Family G K M X) (r w : ℕ)

def Recorded (Z : ℕ) (b : Prop) (p : F.Table) : Prop :=
  ∀ m, let N := r*w
       let B := (F.slice m).setting (F.A m) (F.det m)
       let U := F.unit r w m
       ∃ (us vs : List (U.U →ₗ[K] Space K N))
         (ts xs ys : List (Row K (F.J m × Cell X) N)),
         Route U.input ⊤ ⊥ us ts ∧ Route U.input ⊤ ⊥ vs (xs ++ B.levels N N N :: ys) ∧
         (∀ T ∈ ts, Ticket (F.slice m).chart N Z b T) ∧
         (∀ T ∈ xs ++ ys, Ticket (F.slice m).chart N Z b T) ∧
         ts.length = 1+r*(2*Fintype.card (F.J m)) ∧ xs.length+ys.length = r*(2*Fintype.card (F.J m)) ∧
         (ts.map prodCost).sum - ((xs ++ ys).map prodCost).sum = p m ∧
         ∀ (e : Energy (Space K N)) (x : U.U),
           Chain.work e vs x ≤ 4^(r*(2*Fintype.card (F.J m)))*Chain.work e us x

variable {F r w} {Z : ℕ} {b : Prop} {p : F.Table}

theorem Receipts.recorded (h : F.Receipts r w Z p) : F.Recorded r w Z False p := by
  intro m
  obtain ⟨us,vs,ts,xs,ys,hi,ho,ht,hd,hl⟩ := h m
  exact ⟨us,vs,ts,xs,ys,hi,ho,fun T hT => (ht T hT).ticket,fun T hT => (hd T hT).ticket,hl⟩

theorem Recorded.receipts (h : F.Recorded r w Z b p) : F.Receipts r w Z p := by
  intro m
  obtain ⟨us,vs,ts,xs,ys,hi,ho,ht,hd,hl⟩ := h m
  exact ⟨us,vs,ts,xs,ys,hi,ho,fun T hT => (ht T hT).supply,fun T hT => (hd T hT).supply,hl⟩

end Family

namespace Cyclotomic
variable {E F : Type} [Field E] [NumberField E] {M X Z r w : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hx : (X:ℝ) < M-1)
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  (Y : ℝ) (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)

abbrev Boards (Z : ℕ) := ∀ m : Clusters hζ,
  Lines (Fiber hζ hF m) (orbit hm hx m.val) Y Z

def OnBoard (r w : ℕ) (b : Prop) (p : (family hζ hm hx hF Y A hd).Table)
    (m : Clusters hζ) (Q : Lines (Fiber hζ hF m) (orbit hm hx m.val) Y Z) : Prop :=
       let C := family hζ hm hx hF Y A hd
       let N := r*w
       let B := (C.slice m).setting (C.A m) (C.det m)
       let U := C.unit r w m
       let j := Fintype.card (C.J m)
       ∃ (us vs : List (U.U →ₗ[E] Space E N))
         (ts xs ys : List (Row E (C.J m × Cell X) N)),
         Route U.input ⊤ ⊥ us ts ∧ Route U.input ⊤ ⊥ vs (xs ++ B.levels N N N :: ys) ∧
         ts.length = 1+r*(2*j) ∧ xs.length+ys.length = r*(2*j) ∧
         (∀ (e : Energy (Space E N)) (x : U.U),
           Chain.work e vs x ≤ 4^(r*(2*j))*Chain.work e us x) ∧
         ∀ t : ℝ, (reset Q t).Tracks (C.slice m).chart b ts (xs ++ ys) ∧
           (reset Q t).dot (spanLines r (2*N) j) = p m

def Display (r w : ℕ) (b : Prop) (p : (family hζ hm hx hF Y A hd).Table)
    (Q : Boards hζ hm hx hF Y Z) : Prop :=
  ∀ m, OnBoard hζ hm hx hF Y A hd r w b p m (Q m)

variable {b : Prop} {p : (family hζ hm hx hF Y A hd).Table}

set_option maxHeartbeats 800000 in
theorem boards (h : (family hζ hm hx hF Y A hd).Recorded r w Z b p) :
    ∃ Q : Boards hζ hm hx hF Y Z, Display hζ hm hx hF Y A hd r w b p Q := by
  let C := family hζ hm hx hF Y A hd
  suffices H : ∀ m, ∃ Q, OnBoard (Z:=Z) hζ hm hx hF Y A hd r w b p m Q by
    choose Q hQ using H
    exact ⟨Q,hQ⟩
  intro m
  obtain ⟨us,vs,ts,xs,ys,hi,ho,ht,hg,hl,hl',he,hn⟩ := h m
  obtain ⟨L,hL⟩ := Lines.track (R := orbit hm hx m.val) (Y := Y) rfl ht hg
  refine ⟨L,us,vs,ts,xs,ys,hi,ho,hl,hl',hn,fun t => ⟨hL.reset_at t,?_⟩⟩
  refine ((hL.reset_at t).dot_eq _ ?_ ?_).trans he
  · rw [hl]; exact le_rfl
  · rw [List.length_append,hl']
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

theorem of_receipts (h : (family hζ hm hx hF Y A hd).Receipts r w Z p) :
    ∃ Q : Boards hζ hm hx hF Y Z, Display hζ hm hx hF Y A hd r w False p Q :=
  boards hζ hm hx hF Y A hd h.recorded

end Cyclotomic
end
end Erdos137.Scalar.Sink
