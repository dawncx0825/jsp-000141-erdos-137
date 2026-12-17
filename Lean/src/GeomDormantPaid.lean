import GeomDormant
import GeomRetirement

/- The saved F readings pay for polynomial multiples in a retired
   row. The G readings can be restricted to any lower profile. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor ProbeCalculus Profile WindowPrice WindowPrice.Mux Filter Finset Cascade Prelude
open scoped Classical

namespace Clock
variable {K X D I : Type} [Field K] [Fintype D] [DecidableEq D] {A : Env X}
    (c : I ↪ D) (P : Mux K A Unit D 1) (g : Factor)
    {n q : ℕ} {T u B r₀ : ℝ}
    {γ : Selected c n → Fin (n+1+1) → ℝ}
    (b : ∀ p, Bounds (P.grid g n) p.val (γ p) u B r₀)
    (ht : ∀ p : Selected c n, Late (P.grid g n) p.val u B T)

theorem early_le (i : Selected c n) (k : Live c n q)
    (hi : q < beginAt c i) {r : ℝ} :
    (profile c P g b ht i).G 0 r ≤ (profile c P g b ht k.val.1).G k.val.2.val r := by
  let a := (b k.val.1).fit (ht k.val.1)
  let j := k.val.2.val
  have hj : j+1 < n+1+2 := Nat.succ_lt_succ k.val.2.isLt
  by_cases he : r₀ ≤ r
  · have hp : 0 < T := by linarith only [a.late,start_pos (P.grid g n) k.val.1.val]
    have hT : 3*B ≤ T := by
      have h := a.far (j+1) hj
      rw [step_succ] at h
      exact h.trans (mul_le_of_le_one_right hp.le a.narrow)
    have hg := first_gap c P g i k hi hp
    change _ ≤ Prelude.top (P.grid g n) T k.val.1.val (j+1) at hg
    refine le_trans ?_ (a.strip.supply_bounds j (Nat.lt_of_succ_lt hj) he).1
    change _ ≤ Prelude.top (P.grid g n) T k.val.1.val (j+1) - B/8
    linarith only [prelude_bound c P g b ht i (r := r),hg,hT,a.budget]
  rw [Strip.low _ _ (by omega) (show r < r₀ from lt_of_not_ge he),
    Strip.low _ _ (by omega) (show r < r₀ from lt_of_not_ge he)]

end Clock

namespace Bracket.Fed
variable {K X D J : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
    {P : Mux K A J D N} {v : FinPlace K} {κ T : ℝ} {L : ScaledModel v κ}
    {S : Mux.Schedule P v κ} {R : S.Run T L}
    [Fintype D] [Fintype J] [Finite X] [Nonempty X] [L.WindowLaws]
    {V : Read L.series R.env} {c : Sector} {G H : ℝ → ℝ} {x : Lift L R.Data}

theorem restrict (h : Fed R V c G x) (hg : Radial 0 G) (hh : Radial 0 H)
    (he : ∀ r, 0 < r → H r ≤ G r) : Fed R V c H x := by
  refine ⟨h.clean,h.covered.typed,Read.le_iff.mpr fun W w hw => ?_⟩
  have hx := (World.sees_read h.covered.typed).mp (hw.mono h.covered.read)
  exact (World.sees_read h.covered.typed).mpr ⟨hx.1,hx.2.mono (L.view_mono hh hg he)⟩

variable {α : Type} {w : α → ℝ} (W : Chart L w) (Q : MvPolynomial α K)

def multiply (x : Lift L R.Data) : Lift L R.Data :=
  fun b t => MvPolynomial.eval₂Hom L.emb (W.x b.1) Q * x b t

set_option maxHeartbeats 900000 in
theorem scaled (h : Fed R V c G x) (hg : Radial 0 G) (hh : Radial 0 H)
    {d : ℝ} (hd : 0 < d) (hp : High w d Q)
    (hi : ∀ m ∈ Q.support, v.abv (Q.coeff m) ≤ 1)
    (he : ∀ r, 0 < r → H r - d/r ≤ G r) : Fed R V c H (multiply W Q x) := by
  have hc : Clean R c (multiply W Q x) := by
    filter_upwards [h.clean,W.reduce hp hd hi] with b hx hm
    exact ⟨fun _ _ h' => congrArg (_ * ·) (hx.1 h'),fun t => mul_mem hm.1 (hx.2 t)⟩
  have ht : ∀ᶠ b in L.U, (R.env b).Typed c (image R (multiply W Q x) b) :=
    hc.mono fun b hb _ _ h' => congrArg (L.red b) (hb.1 h')
  refine ⟨hc,ht,Read.le_iff.mpr fun Y y hy => ?_⟩
  have hz := (World.sees_read h.covered.typed).mp (hy.mono h.covered.read)
  refine (World.sees_read ht).mpr ⟨hz.1,?_⟩
  let f (m : Q.support) : Y.Val L.R := fun b r =>
    W.reduced m.val (Q.coeff m.val) b * image R x b (y b r)
  have hf (m : Q.support) : Y.Has (L.view (.full c) .id 0 H) (f m) := by
    obtain ⟨s,hs,hu⟩ := W.poly_value hp hd hi m
    exact hear_term hg hh hz.2 hu (fun r hr =>
      (sub_le_sub_left (div_le_div_of_nonneg_right hs hr.le) _).trans (he r hr))
  apply (World.has_sum (d := univ) (x := f) (fun m _ => hf m)).congr
  filter_upwards [h.clean,W.reduce hp hd hi] with b hx hm
  funext r
  simp only [f,Finset.sum_apply,← Finset.sum_mul]
  change W.coeff Q b * _ = _
  rw [← hm.2]
  exact ((L.lab b.1).red_mul hm.1 (hx.2 _)).symm

end Bracket.Fed
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Clock.early_le
#print axioms Erdos137.Relative.Multiplex.Bracket.Fed.scaled
