import ScalarFrameShadowFlat

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}


def outside (P : Shadow.Stage K A) {Y : Type} (y : P.Y × Y) := (P.proj y.1,y.2)

theorem local_out (P : Shadow.Stage K A) {Y : Type} (N : Env Y) :
    (P.env.prod N).Local (A.prod N) (outside P) := fun _ _ _ h => ⟨P.loc h.1,h.2⟩

structure Product (P : Shadow.Stage K A) where
  D : Type
  [fin : Finite D]
  [ne : Nonempty D]
  env : Env D
  equiv : P.Y ≃ X × D
  iso : P.env.IsIso (A.prod env) equiv
  proj : ∀ y, (equiv y).1 = P.proj y

attribute [instance] Product.fin Product.ne

structure Robust (P : Shadow.Stage K A) : Prop where
  prod : Nonempty (Product P)
  low : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {Y : Type}
    [Finite Y] [Nonempty Y] (N : Env Y) (V : Read L.series (fun _ => A.prod N)),
    V.cost + Asymptotic.const L.U P.base ≤
      (V.comap (fun _ => outside P) ⊔ (P.aux.read L).left (fun _ => N)).cost
  high : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ),
    (P.aux.read L).UB ⊥ (Asymptotic.const L.U (P.base+P.err))

namespace Robust
variable {P : Shadow.Stage K A} {Q : Shadow.Stage K P.env}

theorem start (K : Type) [Field K] [NumberField K] (A : Env X) : Robust (Shadow.Stage.start K A) where
  prod := by
    refine ⟨⟨PUnit,Env.atom default _, (Equiv.prodPUnit X).symm,?_,fun _ => rfl⟩⟩
    intro I x y
    exact ⟨fun h => ⟨h,fun _ => rfl⟩,fun h => h.1⟩
  low := by
    intro v κ L Y _ _ N V
    change V.cost+Asymptotic.const L.U 0 ≤
      (V.comap (fun _ => id) ⊔ ((0 : Test K A).read L).left (fun _ => N)).cost
    rw [map_zero,Read.comap_id,Test.read_zero,Read.left,Read.comap_bot
      (.of_forall fun _ => Env.local_fst),sup_bot_eq,add_zero]
  high L := by
    change ((0 : Test K A).read L).UB ⊥ (Asymptotic.const L.U (0+0))
    simpa using (Read.ub_refl (L:=L.series) (A:=fun _ => A) ⊥)

def combine (p : Product P) (q : Product Q) : Product (P.join Q) where
  D := p.D × q.D
  env := p.env.prod q.env
  equiv := q.equiv.trans ((Equiv.prodCongr p.equiv (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _))
  iso := by
    intro I x y
    exact (q.iso I x y).trans ((and_congr (p.iso I _ _) Iff.rfl).trans and_assoc)
  proj t := (p.proj _).trans (congrArg P.proj (q.proj t))

set_option maxHeartbeats 380000 in
theorem join (hp : Robust P) (hq : Robust Q) : Robust (P.join Q) where
  prod := ⟨combine hp.prod.some hq.prod.some⟩
  low := by
    intro v κ L Y _ _ N V
    have h₁ := hp.low L N V
    let U := V.comap (B:=fun _ => P.env.prod N) (fun _ => outside P) ⊔
      (P.aux.read L).left (fun _ => N)
    have h₂ := hq.low L N U
    unfold U Read.left at h₂
    rw [Read.comap_sup (.of_forall fun _ => local_out Q N),
      Read.comap_comap (.of_forall fun _ => local_out P N) (.of_forall fun _ => local_out Q N),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => local_out Q N),
      sup_assoc] at h₂
    change V.cost + Asymptotic.const L.U (P.base+Q.base) ≤
      (V.comap (B:=fun _ => Q.env.prod N) (fun _ z => (P.proj (Q.proj z.1),z.2)) ⊔
      ((P.aux.pull Q.loc + Q.aux).read L).left (fun _ => N)).cost
    rw [map_add,← add_assoc,Read.left,Test.read_add,Test.read_pull,
      Read.comap_sup (.of_forall fun _ => Env.local_fst),
      Read.comap_comap (.of_forall fun _ => Q.loc) (.of_forall fun _ => Env.local_fst)]
    exact (add_le_add_left h₁ (Asymptotic.const L.U Q.base)).trans h₂
  high L := by
    have hu := ((hp.high L).comap (.of_forall fun _ => Q.loc)).sup (hq.high L)
    rw [Read.comap_bot (.of_forall fun _ => Q.loc),sup_bot_eq,← map_add] at hu
    change ((P.aux.pull Q.loc + Q.aux).read L).UB ⊥
      (Asymptotic.const L.U (P.base+Q.base+(Q.err+P.err)))
    rw [Test.read_add,Test.read_pull,show P.base + Q.base + (Q.err + P.err) =
      P.base + P.err + (Q.base + Q.err) by ring]
    exact hu
end Robust

end
end Erdos137.Scalar.Frame.Cold.Prior
