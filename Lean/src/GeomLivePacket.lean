import GeomLiveReads

/- Every signal in the backward recurrence is typed by the actual
   transition and the terminal. The only slot fees in the result
   are those of the original windows. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {I : Type} [Fintype I] {n m : ℕ} {a u B : ℝ}
  {V : Read L.series A} {c : Cut}
attribute [local instance] Edge.fin
open Async

theorem Edge.typed_out {F G H : I → ℝ → ℝ} {x z : I → signal L X}
    (e : Edge V c a F G H x z) (hx : typed A c x) : typed A c z := by
  intro i
  filter_upwards [e.ok i,eventually_all.mpr hx,e.update i] with b hy ht hu
  intro s t hst
  rw [hu s,hu t,hy hst]
  exact congrArg (_ + ·) (sum_congr rfl fun k _ => sum_congr rfl fun r _ => by rw [ht k hst])

set_option maxHeartbeats 600000 in
theorem Async.typed_path (start : I → ℕ) (z : I → Column (n+1) a u B)
    (x : I → ℕ → signal L X) (last : ∀ i, start i + n ≤ m)
    (step : ∀ q < m, Step start V c z x q)
    (ht : typed A c (fun i => x i n)) :
    ∀ j, j ≤ n → typed A c (fun i => x i j) := by
  suffices h : ∀ d : ℕ, ∀ i j, j ≤ n → m ≤ start i+j+d →
      ∀ᶠ b in L.U, (A b).Typed c.I (x i j b) from
    fun j hj i => h m i j hj (by omega)
  intro d
  induction d with
  | zero =>
    intro i j hj he
    have := last i
    obtain rfl : j = n := by omega
    exact ht i
  | succ d ih =>
    intro i j hj he
    rcases Nat.lt_or_eq_of_le hj with hj|rfl
    · have hq : start i+j < m := by have := last i; omega
      let e : Edge _ _ _ _ _ _ _ _ := step (start i+j) hq
      have hx : typed A c (fun t : Moving start n (start i+j) =>
          x t.val.1 (t.val.2.val+1)) := by
        intro t
        apply ih _ _ t.val.2.isLt
        have := t.property
        omega
      exact e.typed_out hx ⟨(i,⟨j,hj⟩),rfl⟩
    exact ht i

end Erdos137.Relative.Cascade

namespace Erdos137.Relative.Multiplex.Bracket.Group
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade Prelude
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {I : Type} [Fintype I] {u B r₀ : ℝ} {c : Sector}
  (G : Group S T u B r₀ c I)

def error := ∑ i, (4*((N+2:ℕ):ℝ)*B*u -
      c.mass * (∑ j ∈ range (N+2), (G.col i).δ j / (G.col i).l j))

omit [Fintype I] [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
theorem paid [L.WindowLaws] [Bose] (i : I) :
    toll L c (G.col i).base ≤ excess R (G.f i) := by
  have he : (P.core (G.f i)).val = c := congrArg Cut.J (G.sector i)
  have ht := (G.b i).paid R G.norm (G.late i)
  rw [he] at ht
  exact ht

set_option maxHeartbeats 900000 in
theorem packet [L.WindowLaws] [Bose] [Profiles]
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B)
    (y : Signal R) {m : ℕ} (start : I → ℕ)
    (x : I → ℕ → signal L R.Data) (last : ∀ i, start i + (N+1) ≤ m)
    (step : ∀ V, G.Reads R V → ∀ q < m, Async.Step start V (.full c) G.col x q)
    (endpt : ∀ i, ∀ᶠ b in L.U, G.localSignal R i (N+1) b = x i (N+1) b)
    (w : I → ∀ j, R.Data j → L.B) (g : I → L.I → L.B)
    (hg : ∀ i, ∀ᶠ k in L.u, (L.lab k).av (g i k) =
      Real.exp (-(((G.col i).d 0 + (G.col i).δ 0) / L.b k)))
    (hw : ∀ i, ∀ᶠ j in L.U, (R.env j).Typed c (w i j) ∧
      ∀ r, w i j r ∈ (L.lab j.1).S j.2 ∧ L.red j (w i j r) = x i 0 j r)
    (hy : ∀ i, ∀ᶠ j in L.U, (fun r => g i j.1 * w i j r) = y (G.f i) j.1) :
    Packet R y G.f (G.error + G.charge) := by
  obtain ⟨V,hv,h⟩ := G.reads R
  have ht (i : I) := (h.input i (N+1) le_rfl).congr (endpt i)
  have hx := Async.typed_path start G.col x last (step V h) (fun i => (ht i).typed)
  have hh (i : I) : (G.col i).H * (G.col i).r₀ ≤ (G.col i).d 0 + (G.col i).δ 0 :=
    ((G.b i).fit (G.late i)).head (G.start i) (G.base i)
  have hp (i : I) : 0 < (G.col i).d 0 + (G.col i).δ 0 := by
    have ht' : 0 < T := by linarith only [(G.late i).late,start_pos P (G.f i)]
    exact (mul_pos (sq_pos_of_pos ht') (G.b i).positive).trans_le (hh i)
  exact staggered R V hv G.f start c G.col x hx (Fund.layer_le ht)
    last (step V h) hu hu' hb hp hh (fun i => by rw [G.norm,Mux.height,one_mul]; rfl)
    w g hg hw hy (G.paid R) le_rfl

end Erdos137.Relative.Multiplex.Bracket.Group
#print axioms Erdos137.Relative.Cascade.Async.typed_path
#print axioms Erdos137.Relative.Multiplex.Bracket.Group.packet

namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade Prelude
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} {R : S.Run T L}
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {I : Type} [Fintype I] {u B r₀ : ℝ} {c : Sector}

theorem Packet.mono {y : Signal R} {f : I → D} {a b : ℝ}
    (h : Packet R y f a) (hab : a ≤ b) : Packet R y f b := by
  obtain ⟨V,hV,h⟩ := h
  exact ⟨V,hV,h.weaken (add_le_add le_rfl (const_le.mpr hab))⟩

namespace Group

def balanced (δ : ℕ → ℝ) :=
  δ 0 + δ 1 = 0 ∧ ∀ j, δ (j+2) = 0

theorem sum_zero {δ l : ℕ → ℝ} (hd : balanced δ) (he : l 0 = l 1) (n : ℕ) :
    ∑ j ∈ range (n+2), δ j / l j = 0 := by
  induction n with
  | zero =>
    rw [sum_range_succ,sum_range_one,he,← add_div,hd.1,zero_div]
  | succ n ih =>
    rw [sum_range_succ,ih,hd.2,zero_div,add_zero]

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
theorem error_eq (G : Group S T u B r₀ c I) (hd : ∀ i, balanced (G.b i).δ) :
    G.error = (Fintype.card I : ℝ) * (4*((N+2:ℕ):ℝ)*B*u) := by
  have he (i : I) : ∑ j ∈ range (N+2), (G.col i).δ j / (G.col i).l j = 0 :=
    sum_zero (l := (G.col i).l) (hd i) rfl N
  simp [error,he]

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
theorem tendsto_charge (S : Mux.Schedule P v κ) (f : I → D) :
    Tendsto (fun T => ∑ t : I × Fin N, S.slotErr T false (f t.1) t.2)
      atTop (𝓝 0) := by
  simpa using tendsto_finsetSum (univ : Finset (I × Fin N))
    (fun t _ => S.joint_tends_slotErr false (f t.1) t.2)

end Group
end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.Group.error_eq
#print axioms Erdos137.Relative.Multiplex.Bracket.Group.tendsto_charge
