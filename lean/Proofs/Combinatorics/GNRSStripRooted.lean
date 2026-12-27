import Proofs.Combinatorics.GNRSStripTap
import Proofs.Combinatorics.GNRSEarTwin

/-!
# Rooting a strip cross at the gates

Two separate sets of six layers, one along each bank of a strip,
suffice to push the entire middle of each path inside the collar.
No connection between the two banks within a layer is required.
-/

noncomputable section
open scoped Classical
namespace GNRS.Strip
open SimpleGraph Disc Bend Route Set List

variable {V : Type*} {n m : ℕ} {G H : SimpleGraph V} {f : Fin n → V} {g : Fin m → V}
  {I J S : Set V} {L : List V}

/-- Every connected interior piece behind a separator of at most
five vertices lies entirely within J if it touches I. -/
def Shield (G H : SimpleGraph V) (I J S : Set V) : Prop :=
  ∀ X Y, Grid.Separation H X Y → S ⊆ X → (X ∩ Y).ncard ≤ 5 →
    ∀ A ⊆ Y, (G.induce A).Connected → (A ∩ I).Nonempty → A ⊆ J

lemma two_banks [Finite V] (P Q : Layers H S 6)
    (barrier : ∀ i j A, (G.induce A).Connected → (A ∩ I).Nonempty →
      Disjoint (P.layer i) A → Disjoint (Q.layer j) A → A ⊆ J) :
    Shield G H I J S := by
  intro X Y sep sx count A sub conn hit
  obtain ⟨i,off⟩ := P.survives sep sx sub (by omega)
  obtain ⟨j,away⟩ := Q.survives sep sx sub (by omega)
  exact barrier i j A conn hit off away

lemma one_band [Finite V] (P : Layers H S 6) (h : P.shield G I J) :
    Shield G H I J S :=
  two_banks P P (fun i _ A c m u _ => h i A c m u)

/-- A collar between the actual rim and the designated gates. -/
structure Collar (G H : SimpleGraph V) (I J : Set V) (f : Fin n → V) (g : Fin m → V) where
  band : Band G H I f
  gates : Gates H f J g
  protect : Shield G H I J (Set.range f)

theorem rooted [Finite V] [NeZero m] (c : Collar G H I J f g)
    (cross : Ear.Crooked G S f 2) : Ear.Crooked G (J ∪ Set.range g) g 2 := by
  obtain ⟨M,U,w,two⟩ := tighten cross H
  obtain ⟨X,Y,sep,sx,ty,small⟩ := cross_separator w two c.band
  have sub : targets M U ⊆ J := by
    rintro x ⟨p,hp,m⟩
    have inY : (U p).core ⊆ Y := fun _ h => ty ⟨p,hp,h⟩
    exact c.protect X Y sep sx small _ inY (w.holds p hp).conn
      (w.enters w.crooked c.band hp) m
  obtain ⟨h,card⟩ := c.gates.renew w.toPacking w.crooked (by omega) sub
  obtain ⟨W,r⟩ := c.gates.crop w.toPacking w.crooked.toMatching c.band.sub sub
  exact ⟨_,W,h,card.trans two,r⟩

/-- Two trimmed alternating paths realize a crooked transaction of
order two. The cut positions are taken at the first path's ends. -/
lemma of_cross (nd : L.Nodup) (bad : ¬ Clear G S L) : Ear.Crooked G S L.get 2 := by
  obtain ⟨p⟩ := Ear.twin nd (Subset.rfl : S ⊆ S) (Subset.rfl : nodes L ⊆ nodes L)
    inter_subset_right bad
  have many := Ear.crossing nd p.first (fun _ : Unit => p.b) (fun _ => p.d)
    (fun _ => p.Q) (fun _ => p.second) (fun _ _ ne => (ne (Subsingleton.elim _ _)).elim)
    (fun _ => p.apart) (fun _ => ⟨_,List.IsRotated.refl _,p.order⟩)
  simpa using many

theorem root_cross [Finite V] [NeZero m] (c : Collar G H I J L.get g)
    (bad : ¬ Clear G S L) : Ear.Crooked G (J ∪ Set.range g) g 2 :=
  rooted c (of_cross c.band.inj.nodup bad)

#print axioms Shield
#print axioms two_banks
#print axioms one_band
#print axioms Collar
#print axioms rooted
#print axioms of_cross
#print axioms root_cross
end GNRS.Strip
