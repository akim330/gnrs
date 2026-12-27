import Proofs.Combinatorics.GNRSStripTurn

/-!
# A crossing between opposite banks of a window

After turning the contacts along the rail, attach each end by an
actual edge to its corresponding outer grid cell. The two disjoint
reserves still lie in the prescribed support D of the window. Hence
the construction can be carried out independently in disjoint windows.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set

variable {V : Type*} {m : ℕ} {G H : SimpleGraph V} {J D P Q : Set V} {g : Fin m → V}
  {A B : ℕ → Set V} {L R : ℕ} {i j k l : Fin m}

/-- The four touch edges expose two crossed connections in the
closed column interval [L,R]. -/
structure Swap (G : SimpleGraph V) (D : Set V) (A B : ℕ → Set V) (L R : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  limits : L ≤ a ∧ a < b ∧ b ≤ R ∧ L ≤ c ∧ c < d ∧ d ≤ R
  P : Set V
  Q : Set V
  subP : P ⊆ D
  subQ : Q ⊆ D
  connP : (G.induce P).Connected
  connQ : (G.induce Q).Connected
  dis : Disjoint P Q
  first : Touch G (A a) P
  second : Touch G (A b) Q
  third : Touch G (B d) P
  fourth : Touch G (B c) Q

/-- On each straight side the rank-to-column map is strict in the
appropriate direction. Any number of intermediate grid columns can
be unused. The two copies of the left spare bar are identified. -/
structure Access (G : SimpleGraph V) (J D : Set V) (g : Fin m → V)
    (A B : ℕ → Set V) (L R : ℕ) extends Rail G J D g where
  close : cell last = cell 0
  col : ℕ → ℕ
  bound : ∀ ⦃r⦄, r ≤ last → L ≤ col r ∧ col r ≤ R
  inc : ∀ ⦃r s⦄, r < s → s ≤ turn → col r < col s
  dec : ∀ ⦃r s⦄, turn ≤ r → r < s → s ≤ last → col s < col r
  upper : ∀ ⦃r⦄, r ≤ turn → Touch G (A (col r)) (cell r)
  lower : ∀ ⦃r⦄, turn ≤ r → r ≤ last → Touch G (B (col r)) (cell r)

namespace Access
variable (T : Access G J D g A B L R) {X Y Z W : Span} {r : ℕ}

lemma subset (s : X.sees T.last r) : T.cell r ⊆ T.strip X := by
  rcases s with h|⟨rfl,h⟩|⟨rfl,h⟩
  · exact fun _ m => ⟨_,h,m⟩
  · rw [← T.close]
    exact fun _ m => ⟨_,h,m⟩
  rw [T.close]
  exact fun _ m => ⟨_,h,m⟩

lemma left (s : X.sees T.last r) : T.cell r ⊆ T.lift P X Z :=
  fun _ h => .inl (.inr (T.subset s h))

lemma right (s : Z.sees T.last r) : T.cell r ⊆ T.lift P X Z :=
  fun _ h => .inr (T.subset s h)

include T in
theorem swap (sub : H ≤ G) (inj : Function.Injective g)
    (h : Ear.Crooked H (J ∪ Set.range g) g 2) : Nonempty (Swap G D A B L R) := by
  obtain ⟨i,j,k,l,ij,jk,kl,P,Q,p,q,dis⟩ := two inj h
  have p' : Thread G (J ∪ Set.range g) (Set.range g) (g i) (g k) P :=
    { p with conn := p.conn.mono (fun _ _ e => sub e) }
  have q' : Thread G (J ∪ Set.range g) (Set.range g) (g j) (g l) Q :=
    { q with conn := q.conn.mono (fun _ _ e => sub e) }
  obtain ⟨X,Y,Z,W,u,v,w,t,x,y,z,s,xy,xw,zy,zw,a,b,c,d,ab,bt,tc,cd,dn,or⟩ :=
    plan (T.start i) (T.mono ij) (T.mono jk) (T.mono kl) (T.stop l) (T.avoid i)
      (T.avoid j) (T.avoid k) (T.avoid l) T.pos T.lt
  obtain ⟨ps,pc⟩ := T.lift_good p' u w x z
  obtain ⟨qs,qc⟩ := T.lift_good q' v t y s
  have off := T.lift_dis p' q' dis u v w t x y z s xy xw zy zw
  have lim := And.intro (T.bound ((ab.le.trans bt).trans T.lt.le)).1
    (And.intro (T.inc ab bt) (And.intro (T.bound (bt.trans T.lt.le)).2
      (And.intro (T.bound dn).1 (And.intro (T.dec tc cd dn)
        (T.bound (cd.le.trans dn)).2))))
  have U := T.upper (ab.le.trans bt)
  have V := T.upper bt
  have M := T.lower tc (cd.le.trans dn)
  have N := T.lower (tc.trans cd.le) dn
  rcases or with ⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩
  · exact ⟨⟨_,_,_,_,lim,_,_,ps,qs,pc,qc,off,U.mono Subset.rfl (T.left ha),
      V.mono Subset.rfl (T.left hb),M.mono Subset.rfl (T.right hc),
      N.mono Subset.rfl (T.right hd)⟩⟩
  · exact ⟨⟨_,_,_,_,lim,_,_,qs,ps,qc,pc,off.symm,U.mono Subset.rfl (T.left ha),
      V.mono Subset.rfl (T.right hb),M.mono Subset.rfl (T.right hc),
      N.mono Subset.rfl (T.left hd)⟩⟩
  exact ⟨⟨_,_,_,_,lim,_,_,qs,ps,qc,pc,off.symm,U.mono Subset.rfl (T.right ha),
    V.mono Subset.rfl (T.left hb),M.mono Subset.rfl (T.left hc),
    N.mono Subset.rfl (T.right hd)⟩⟩

end Access

#print axioms Swap
#print axioms Access
#print axioms Access.subset
#print axioms Access.left
#print axioms Access.right
#print axioms Access.swap
end GNRS.Strip
