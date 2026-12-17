import GeomLivePayment
import UpExtend

/- The full rectangular sweep keeps inactive paths in the ambient
   space. An inactive phase is one, even at a zero of the live phases. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField
open scoped Classical BigOperators

namespace Clock
variable {I D : Type} [Fintype D] [DecidableEq D] (c : I ↪ D) {n q : ℕ}

def liveRow (n q : ℕ) : Live c n q ↪ Selected c n where
  toFun p := p.val.1
  inj' i j h := by
    refine Subtype.ext (Prod.ext h (Fin.ext ?_))
    have hi : beginAt c i.val.1 + i.val.2.val = q := i.property
    change i.val.1 = j.val.1 at h
    rw [h] at hi
    exact Nat.add_left_cancel (hi.trans j.property.symm)

theorem liveRow_iff (p : Selected c n) :
    p ∈ Set.range (liveRow c n q) ↔ beginAt c p ≤ q ∧ q < beginAt c p + (n+2) := by
  constructor
  · rintro ⟨⟨⟨p,j⟩,h⟩,rfl⟩
    change beginAt c p + j.val = q at h
    change beginAt c p ≤ q ∧ q < beginAt c p + (n+2)
    omega
  rintro ⟨h,h'⟩
  exact ⟨⟨(p,⟨q-beginAt c p,by omega⟩),Nat.add_sub_of_le h⟩,rfl⟩

def spread (d : Vec (Live c n q)) : Vec (Selected c n) :=
  fun i => if h : ∃ k, liveRow c n q k = i then d h.choose else 1

theorem spread_at (d : Vec (Live c n q)) (k : Live c n q) :
    spread c d (liveRow c n q k) = d k := by
  have h : ∃ i, liveRow c n q i = liveRow c n q k := ⟨k,rfl⟩
  rw [spread,dite_eq_left h,(liveRow c n q).injective h.choose_spec]

theorem spread_off (d : Vec (Live c n q)) (i : Selected c n)
    (h : i ∉ Set.range (liveRow c n q)) : spread c d i = 1 := dite_eq_right h

theorem spread_le (d : Vec (Live c n q)) (hd : ∀ i, ‖d i‖ ≤ 1) (i : Selected c n) :
    ‖spread c d i‖ ≤ 1 := by
  rw [spread]; split
  · exact hd _
  simp

theorem spread_unit (d : Vec (Live c n q)) (hd : ∀ i, ‖d i‖ = 1) (i : Selected c n) :
    ‖spread c d i‖ = 1 := by
  rw [spread]; split
  · exact hd _
  simp

end Clock

namespace Gather
open Clock
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n q : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] [Nonempty X] (v : InfinitePlace E)
  (τ : AlgebraicClosure E →+* ℂ) (b : ℕ)
  (z : Act G m D n → ℂ)

def blade (q : ℕ) (i : Edge G (D := D) m n q) :=
  (turn G P g m hk v n q).factor i * z i.val

def disk (n : ℕ) := {z : Act G m D n → ℂ // ∀ a, ‖z a‖ ≤ panel G P g m hk v n a}

variable (a : disk G P g m hk v n)
omit [Nonempty X] in
theorem blade_le (q : ℕ) (i : Edge G (D := D) m n q) :
    ‖blade G P g m hk v a.val q i‖ ≤ 1 := by
  have he := spin_unit G P g m hk v (fun t => (panel G P g m hk v n t:ℂ))
    (fun _ => by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < panel G P g m hk v n _ from exp_pos _)]) i
  rw [blade,norm_mul]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < panel G P g m hk v n _ from exp_pos _)] at he
  exact (mul_le_mul_of_nonneg_left (a.property i.val) (norm_nonneg _)).trans_eq he

def sheet (q : ℕ) :
    Step (Selected (pin G D m) n) (((G.mux P).grid g n).Assign b) where
  N := (liveNode G (D := D) m hk v n q).extend (liveRow (pin G D m) n q)
  h x := injectVec (liveRow (pin G D m) n q)
    (loader G P g m hk v n q (obs G P g m v τ x))
  d := spread (pin G D m) (blade G P g m hk v a.val q)
  hd := spread_le _ _ (blade_le G P g m hk v a q)

omit [Nonempty X] in
theorem sweep_cost (x : ((G.mux P).grid g n).Assign b) (l : List ℕ) :
    Chain.bill (startVector G P g m τ b) x (l.map (sheet G P g m hk v τ b a)) =
      energy (startVector G P g m τ b x) + (l.map (occupied G P g m hk v τ b x)).sum := by
  induction l with
  | nil => simp [Chain.bill]
  | cons q l h =>
    rw [List.map_cons,Chain.bill,h,List.map_cons,List.sum_cons]
    simp only [sheet,Node.extend_cost,occupied]
    ring

def tour := (List.range (last (D ⊕ G.Col) n + 2)).map (sheet G P g m hk v τ b a)

theorem tour_price (he : τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding) :
    (𝔼 x, Chain.bill (startVector G P g m τ b) x (tour G P g m hk v τ b a)) / 2 ≤
      markerDue G P g hk v n m := by
  have hs (f : ℕ → ℝ) (r : ℕ) : ((List.range r).map f).sum = ∑ i ∈ range r, f i := by
    induction r with
    | zero => simp
    | succ r h => simp [List.range_succ,h,sum_range_succ]
  simpa only [tour,sweep_cost,markBill,hs] using mark_payment G P g m hk v τ b he n

omit [Nonempty X] in
theorem tour_unit (hz : ∀ i, ‖a.val i‖ = panel G P g m hk v n i) :
    ∀ s ∈ tour G P g m hk v τ b a, ∀ i, ‖s.d i‖ = 1 := by
  intro s hs
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hs
  exact spread_unit _ _ (spin_unit G P g m hk v a.val hz)

end Gather
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Gather.tour_price
#print axioms Erdos137.Relative.Multiplex.Gather.tour_unit
