import ScalarFrameTile

/- Multiplicative propagation through arbitrary powers of the same
branch element. Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/JetBounds/Gate.lean (Apache 2.0). -/
namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) {s : Jets.Slot p K} {I : Sector} {c : Cut}
  {W : World L} {x y : W.Val T.X} {f g k : Strip b} {a : Angle}
  {j l : ℕ}

def etaPow (s : Jets.Slot p K) (j : ℕ) (W : World L) : W.Val T.X :=
  fun i _ => T.C.rep (P.eta s ^ j) i

theorem supply_pow {A : BProbe L c.J T.X}
    (hx : W.Supplies c (T.C.star (P.eta s ^ j) A) x) :
    W.Supplies c A (etaPow T s j W * x) :=
  World.Supplies.image hx

theorem correct_pow (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    (hx : W.Has (T.jet I s j f).raw x) :
    ∃ x' e, W.Has (T.F I f).raw x' ∧ W.Has (Probe.tap 0 : Probe L I _) e ∧
      x = x' + etaPow T s j W * e := by
  rw [jet_ker T I hs hj, Coeff.has_ker] at hx
  obtain ⟨e, h, hx⟩ := hx
  exact ⟨x - etaPow T s j W * e, e, hx, h, (sub_add_cancel ..).symm⟩

private theorem expand {d r x' y' e z : W.Val T.X}
    (hx : x = x' + d*e) (hy : y = y' + r*z) :
    x*y = x'*y' + d*(e*y') + r*(x'*z) + d*(r*(e*z)) := by
  rw [hx,hy]; ring

/-- Orders add across a multiplication gate. The two input gates
need only transmit against the opposite zero tap. -/
theorem gate_product (hs : s.1 ≤ b.shifts) (hn : 2*(j+l) ≤ b.n)
    (hf : Strip.Gate a f ⊥ k) (hg : Strip.Gate a ⊥ g k)
    (hx : W.Has (T.jet a.left s j f).raw x)
    (hy : W.Has (T.jet a.right s l g).raw y) :
    W.Supplies (output a) (T.jet a.mid s (j+l) k) (x*y) := by
  obtain ⟨x',e,hx',he,ex⟩ := correct_pow T hs (by omega) hx
  obtain ⟨y',z,hy',hz,ey⟩ := correct_pow T hs (by omega) hy
  rw [expand T ex ey]
  have yz : W.Has (T.F a.right ⊥).raw y' := by
    rw [Jets.Frame.F_bot]
    exact hy'.mono (floor _)
  have he' : W.Has (T.F a.left ⊥).raw e := by rw [Jets.Frame.F_bot]; exact he
  have hz' : W.Has (T.F a.right ⊥).raw z := by rw [Jets.Frame.F_bot]; exact hz
  refine ((((T.gate_F hf hx' yz).mono (T.jet_le _ _ _ _)).add
    ((T.gate_F hg he' hy').mono (T.jet_le _ _ _ _) |>.mul_const (T.stable_jet _ _ _ _)
      (T.C.rep (P.eta s ^ j)))).add
    ((T.gate_F hf hx' hz').mono (T.jet_le _ _ _ _) |>.mul_const (T.stable_jet _ _ _ _)
      (T.C.rep (P.eta s ^ l)))).add (supply_pow T (s:=s) (j:=j)
        (supply_pow T (s:=s) (j:=l) ?_))
  rw [← Coeff.star_mul,← pow_add,jet_kill T _ hs hn]
  exact World.supplies_bot_mul a.left_le a.right_le he hz

theorem gate_left (hs : s.1 ≤ b.shifts) (hn : 2*j ≤ b.n)
    (hf : Strip.Gate a f ⊥ k)
    (hx : W.Has (T.jet a.left s j f).raw x)
    (hy : W.Has (Probe.tap 0 : Probe L a.right _) y) :
    W.Supplies (output a) (T.jet a.mid s j k) (x*y) := by
  obtain ⟨x',e,hx',he,ex⟩ := correct_pow T hs hn hx
  rw [ex,add_mul,mul_assoc]
  refine ((T.gate_F hf hx' ?_).mono (T.jet_le _ _ _ _)).add (supply_pow T ?_)
  · rw [Jets.Frame.F_bot]; exact hy
  rw [jet_kill T _ hs hn]
  exact World.supplies_bot_mul a.left_le a.right_le he hy

theorem gate_right (hs : s.1 ≤ b.shifts) (hn : 2*l ≤ b.n)
    (hg : Strip.Gate a ⊥ g k)
    (hx : W.Has (Probe.tap 0 : Probe L a.left _) x)
    (hy : W.Has (T.jet a.right s l g).raw y) :
    W.Supplies (output a) (T.jet a.mid s l k) (x*y) := by
  obtain ⟨y',z,hy',hz,ey⟩ := correct_pow T hs hn hy
  rw [ey,mul_add,mul_left_comm x]
  refine ((T.gate_F hg ?_ hy').mono (T.jet_le _ _ _ _)).add (supply_pow T ?_)
  · rw [Jets.Frame.F_bot]; exact hx
  rw [jet_kill T _ hs hn]
  exact World.supplies_bot_mul a.left_le a.right_le hx hz

theorem gate_optional (hs : s.1 ≤ b.shifts) (hn : 2*(j+l) ≤ b.n)
    (hf : 0 < j → Strip.Gate a f ⊥ k) (hg : 0 < l → Strip.Gate a ⊥ g k)
    (hx : W.Has (T.jet a.left s j f).raw x)
    (hy : W.Has (T.jet a.right s l g).raw y) :
    W.Supplies (output a) (T.jet a.mid s (j+l) k) (x*y) := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · rw [zero_add]
    rcases Nat.eq_zero_or_pos l with rfl|hl
    · rw [T.jet_zero _ hs]
      exact World.supplies_bot_mul a.left_le a.right_le
        (hx.mono (floor _)) (hy.mono (floor _))
    exact gate_right T hs (by omega) (hg hl) (hx.mono (floor _)) hy
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · exact gate_left T hs hn (hf hj) hx (hy.mono (floor _))
  exact gate_product T hs hn (hf hj) (hg hl) hx hy

end
end Erdos137.Scalar.Frame.Cold
