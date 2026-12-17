import ScalarFrameFeeScale

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar
open Real (log exp)
open scoped Classical BigOperators Topology
noncomputable section

variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e δ w W L B ω : ℝ} {n d G : ℕ}
    {Q' P' : Type} {n' : ℕ} {p : Q' → P' → Fin n' → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    [Fintype ι] (u : Tape K ι S t) (ds : List (Pass K ι p t))
    [Fintype Z] [Fintype Q] (F : Factory K Z Q n e H weight I d T J)

structure Windows (G : ℕ) : Prop where
  old : ∀ a ∈ ds, ∀ i, a.κ ≤ eps G * (u.bands i).lo
  steps : ordered ds (eps G)
  period : ∀ a ∈ ds, FitsPeriod a.s a.tiles (eps G)

omit [Fintype ι] in
theorem windows_of_separated
    (M : Pass K ι p t → ℝ) (hG : (log G)^2 ≤ (G:ℝ)/2)
    (hM : ∀ a ∈ ds, 0 < M a)
    (hκ : ∀ a ∈ ds, a.κ = M a * exp ((G:ℝ)/2))
    (hu : ∀ a ∈ ds, ∀ i, log (M a) + G ≤ log (u.bands i).lo)
    (hs : ds.Pairwise fun a a' =>
      ∀ j i k, log (M a') + G ≤ log (a.tiles.B j i k).lo)
    (hp : ∀ a ∈ ds, FitsPeriod a.s a.tiles (eps G)) : Windows u ds G := by
  refine ⟨fun a ha i => ?_,?_,hp⟩
  · rw [hκ a ha]
    exact spaced G hG (hM a ha) _ (hu a ha i)
  · clear hu hp
    unfold ordered
    induction ds with
    | nil => simp
    | cons a ds ih =>
      obtain ⟨hh,hs⟩ := List.pairwise_cons.mp hs
      refine List.pairwise_cons.mpr ⟨?_,ih (fun b hb => hM b (.tail _ hb))
        (fun b hb => hκ b (.tail _ hb)) hs⟩
      intro b hb j i k
      rw [hκ b (.tail _ hb)]
      exact spaced G hG (hM b (.tail _ hb)) _ (hh b hb j i k)

def logCeiling :=
  worst (fun i : Fin ds.length => log (ds.get i).v.resPrime.val)

omit [Fintype ι] in
theorem logCeiling_ge (a : Pass K ι p t) (h : a ∈ ds) :
    log a.v.resPrime.val ≤ logCeiling ds := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
  exact le_worst (fun j : Fin ds.length => log (ds.get j).v.resPrime.val) i

def relativeMass (scale : ℝ) :=
  (accumulated u load + freshMass ds S) / scale

/-- All parameters are computed on the initial alphabet, the factory
and the newly introduced windows. No intermediate alphabets are built. -/
def coefficient (ω : ℝ) :=
  constant F (logCeiling ds) (size F.b u + increase ds F.b)
    (relativeMass u ds (n * (Fintype.card Q:ℝ) * ω)) ω t ds.length

set_option maxHeartbeats 800000 in
theorem measured [Nonempty Q] [NeZero n] (ht : 0 ≤ t) (hω : 0 < ω)
    (hw : Windows u ds G) (hg : 4*(log G)^2 ≤ F.ℓ) :
    mixedBudget F S (size F.b u) (accumulated u density) (accumulated u correction) ds ≤
      eps G * coefficient u ds F ω * (n * (Fintype.card Q:ℝ) * ω) := by
  have hscale : 0 < n * (Fintype.card Q:ℝ) * ω := by
    have hn := NeZero.pos n
    have hq : 0 < Fintype.card Q := Fintype.card_pos
    positivity
  have hL : accumulated u load + freshMass ds S ≤
      relativeMass u ds (n * (Fintype.card Q:ℝ) * ω) * (n * (Fintype.card Q:ℝ) * ω) := by
    rw [relativeMass,div_mul_cancel₀ _ hscale.ne']
  exact (scaled u ds F ht (eps_pos G).le (size_nonneg F.b u) hω le_rfl hL hw.old
    hw.steps (logCeiling_ge ds) hw.period).trans
    (mul_le_mul_of_nonneg_right (quote_le F hω hg _) hscale.le)

theorem eventual_price (m d : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ c : ℝ, c ≤ (G:ℝ)^m → eps G * c ≤ 1/(G:ℝ)^d := by
  filter_upwards [(decay (m+d)).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0:ℕ)] with G hh hg c hc
  change eps G * (G:ℝ)^(m+d) < 1 at hh
  refine (mul_le_mul_of_nonneg_left hc (eps_pos G).le).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [pow_add,← mul_assoc] at hh
  exact hh.le

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms windows_of_separated
#print axioms measured
#print axioms eventual_price
