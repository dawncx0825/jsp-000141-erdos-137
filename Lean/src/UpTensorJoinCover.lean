import UpTensorJoinMarks
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Real
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar Erdos137.Price
namespace Plan
variable {top ρ : ℝ} (L : Plan K σ G n b top)
    (k : Λ → ℕ) (base : History G σ → ℝ)
open Erdos137.Up

/-- A certificate for the order at one slot, entirely in the finite tape. -/
structure Cover (a : History G σ) (j : Fin G → Fin n) (τ : Gal(K/ℚ))
    (D : Band) (m : ℕ) where
  R : L.P → Prop
  pad : Padding
  B : Band
  height : ℝ
  pos : 0 < height
  root : L.d = 0
  small : L.e < 1
  weights : ∀ l, 0 < L.weight l
  margin : ∀ l d, L.weight l = 1/(2:ℝ)^d →
    pad.z ≤ (1-L.e)^d ∧ levelTop top d ≤ L.t
  order : countAt R L.T = m
  band : B.scale height pos = D
  seen : ∀ l, R l → ∀ i, (L.tape a).includes (L.p j l i) τ⁻¹
      (B.scale (L.weight l * height) (mul_pos (weights l) pos)) pad

variable {a : History G σ} {j : Fin G → Fin n} {τ : Gal(K/ℚ)}
    {D : Band} {m : ℕ} {κ : ℝ} {v : FinPlace K} [Profiles]
    {M : ScaledModel v κ} {V : World M.series}

set_option maxHeartbeats 1800000 in
theorem Cover.emits (c : L.Cover a j τ D m) (i : Fin b) {h : ℝ} (hh : h ≤ top)
    {x : V.Val (fun _ => (L.snapshot a).Ω)}
    (hx : V.Sees ((L.snapshot a).marker.read M) x) :
    Emits M V τ L.J D m h (fun t w => (L.snapshot a).value (x t w) j i) := by
  have hm (l d) (hw : L.weight l = 1/(2:ℝ)^d) :
      c.pad.z ≤ (1-L.e)^d ∧ levelTop h d ≤ L.t :=
    ⟨(c.margin l d hw).1,(mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 3^d)).trans
      (c.margin l d hw).2⟩
  have ht : top ≤ L.H j := by simpa [c.root,levelTop] using L.hu j
  have htight : tight L.e L.d (c.B.scale c.height c.pos) D := by
    rw [c.root,c.band]
    exact tight_root _ _
  have hr := (L.tape a).emission L.F L.hs (L:=M) (W:=V) (z:=x) hx j i τ⁻¹ c.R
    c.pad c.B c.pos c.small c.weights c.seen (hh.trans ht) hm htight
  have h0 : levelTop h L.d = h := by simp [levelTop,c.root]
  rw [inv_inv,c.order,h0] at hr
  exact hr

theorem marker_seen (l : Λ) {x : V.Val (fun _ => (L.family k base a).Y)}
    (hx : V.Sees (((L.family k base a).T l).read M) x) :
    V.Sees ((L.snapshot a).marker.read M) x := by
  let x₀ : V.Val (fun _ => (L.snapshot a).Ω) := x
  have he : V.Sees (((L.snapshot a).marker +
      outputs (modrow L.c L.hc (k l) top) (L.snapshot a).typed).read M) x₀ := hx
  rw [Test.read_add,World.sees_sup] at he
  exact he.1

end Plan
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms Plan.Cover.emits
#print axioms Plan.marker_seen
