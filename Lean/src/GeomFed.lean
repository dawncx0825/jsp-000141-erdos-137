import GeomCrossSlot

/- Keep ambient typing and the precise reduced reading together.
   The seed integrality argument follows OpenAI math d8a83e95,
   Sensor/Lift.lean, Apache 2.0. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor ProbeCalculus Profile WindowPrice Filter Finset Cascade NumberField
open scoped Classical
variable {K X D J : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
    {P : Mux K A J D N} {v : FinPlace K} {κ T : ℝ} {L : ScaledModel v κ}
    {S : Mux.Schedule P v κ} (R : S.Run T L)
    [Fintype D] [Fintype J] [Finite X] [Nonempty X]

def image (x : Lift L R.Data) : signal L R.Data := fun b t => L.red b (x b t)

def Clean (c : Sector) (x : Lift L R.Data) :=
  ∀ᶠ b in L.U, (R.env b).Typed c (x b) ∧ ∀ t, x b t ∈ (L.lab b.1).S b.2

structure Fed (V : Read L.series R.env) (c : Sector) (G : ℝ → ℝ)
    (x : Lift L R.Data) : Prop where
  clean : Clean R c x
  covered : Fund R V (.full c) G (image R x)

variable {R} {V : Read L.series R.env} {c : Sector} {G : ℝ → ℝ}
    {x y : Lift L R.Data}

theorem Fed.add (hx : Fed R V c G x) (hy : Fed R V c G y) : Fed R V c G (x+y) := by
  constructor
  · filter_upwards [hx.clean,hy.clean] with b hu hv
    exact ⟨fun _ _ h => congrArg₂ (· + ·) (hu.1 h) (hv.1 h),fun t => add_mem (hu.2 t) (hv.2 t)⟩
  apply (hx.covered.add hy.covered).congr
  filter_upwards [hx.clean,hy.clean] with b hu hv
  exact funext fun t => ((L.lab b.1).red_add (hu.2 t) (hv.2 t)).symm

theorem Fed.zero : Fed R V c G 0 := by
  refine ⟨.of_forall (fun _ => ⟨fun _ _ _ => rfl,fun _ => zero_mem _⟩),?_⟩
  apply (Fund.constant (fun _ => 0)).congr
  exact .of_forall fun b => funext fun _ => ((L.lab b.1).red_zero _).symm

theorem Fed.sum {I : Type} [Fintype I] {y : I → Lift L R.Data}
    (hy : ∀ i, Fed R V c G (y i)) : Fed R V c G (∑ i, y i) := by
  induction (univ : Finset I) using Finset.induction_on with
  | empty => rw [sum_empty]; exact Fed.zero
  | insert i d hi ih => rw [sum_insert hi]; exact (hy i).add ih

variable (R)

def source (i : D) (j : Fin N) : Lift L R.Data :=
  fun _ x => R.σ (R.e ((P.win i).x (x.1 (P.page i j))) +
    Seed.value R.F (x.2 ⟨i,j.castSucc,P.core i⟩))

def tail (i : D) : Lift L R.Data :=
  fun _ x => R.σ (Seed.value R.F (x.2 ⟨i,Fin.last N,P.core i⟩))

omit [Fintype D] [Fintype J] [Finite X] [Nonempty X] in
theorem seed_mem : ∀ᶠ (b : L.ι) in L.U, ∀ y : Seed (R.b b.1),
    R.σ (Seed.value R.F y) ∈ (L.lab b.1).S b.2 := by
  rw [L.eventually_iff]
  apply Eventually.of_forall
  intro i
  dsimp only
  refine eventually_all.mpr fun x => ?_
  exact (L.lab i).eventually_mem_S
    ((L.lab i).mem_O_of_isIntegral ((Seed.value_integral R.F x).map R.σ.toIntAlgHom))

omit [Finite X] [Nonempty X] in
theorem tail_clean (i : D) (hi : (P.win i).cut = .full c) : Clean R c (tail R i) := by
  have hc : (P.core i).val ≤ c := (congrArg Cut.J hi).le
  filter_upwards [seed_mem R] with b hb
  refine ⟨?_,fun _ => hb _⟩
  intro x y h
  unfold tail
  rw [h.2 ⟨i,Fin.last N,P.core i⟩ hc]

theorem source_fed (i : D) (hi : (P.win i).cut = .full c) (j : Fin N)
    (hl : R.live = true) (hs : Fund R V (.full c) G (raw R (.slot i j (P.core i)))) :
    Fed R V c G (source R i j) := by
  have hc : (P.core i).val ≤ c := (congrArg Cut.J hi).le
  constructor
  · filter_upwards [seed_mem R] with b hb
    constructor
    · intro x y h
      have hh := (P.win i).typed
      rw [hi] at hh
      unfold source
      rw [hh (h.1 _),h.2 ⟨i,j.castSucc,P.core i⟩ hc]
    intro x
    rw [source,map_add,← RingHom.comp_apply,R.emb]
    exact add_mem (L.emb_mem _ _ _) (hb _)
  apply hs.congr
  filter_upwards [seed_mem R] with b hb
  funext x
  simp only [image,source,map_add,← RingHom.comp_apply R.σ R.e,R.emb,raw,
    Mux.Schedule.Run.sig,hl,ite_true,Mux.Schedule.Run.noise]
  exact (congrArg (· + _) (L.red_emb ..).symm).trans
    ((L.lab b.1).red_add (L.emb_mem _ _ _) (hb _)).symm

end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.Fed.sum
#print axioms Erdos137.Relative.Multiplex.Bracket.source_fed
#print axioms Erdos137.Relative.Multiplex.Bracket.tail_clean
