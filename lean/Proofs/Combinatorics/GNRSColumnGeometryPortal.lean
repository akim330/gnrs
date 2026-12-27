import Proofs.Combinatorics.GNRSColumnGeometryConnector
import Proofs.Combinatorics.GNRSColumnBand

/-!
# Two portals for the entrances of a high component

This is the two-portal lemma of the pinned `geometry.tex`. We allow
a finite cap B above the range of thresholds. All distances used to
locate the portals are strictly below that cap. The final cover uses
actual routes in the band, including every point of an entrance column.

For each entrance midpoint choose a route from the source of length
less than t+a. Every visited column outside the strict low sublevel
at t−12a can reach the endpoint within 14a. The connected interiors
of three disjoint such families would give the forbidden minor.
-/

noncomputable section
namespace GNRS.Column.Root
open SimpleGraph Problem Separation.Packing

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V} {R : Root G l o}
  {D : R.Contour} {L : R.Links} {I : Set ℝ} {u v w i j : R.Index} {s t r k m : ℝ}

namespace Links.Travel

lemma finish (p : L.Travel I u s v t r) : t ∈ I := by
  induction p with
  | start h => exact h
  | vertical _ h _ => exact h
  | cross _ _ ih => exact ih

lemma join (p : L.Travel I u s v t r) (q : L.Travel I v t w m k) :
    L.Travel I u s w m (r+k) := by
  induction q with
  | start => simpa using p
  | vertical _ h ih => rw [← add_assoc]; exact ih.vertical h
  | cross _ sw ih => exact ih.cross sw

lemma back (p : L.Travel I u s v t r) : L.Travel I v t u s r := by
  induction p with
  | start h => exact .start h
  | @vertical i s t r p ht ih =>
    have q := (Travel.vertical (D := L) (a := i) (.start ht) p.finish).join ih
    rwa [zero_add, abs_sub_comm, add_comm] at q
  | cross p sw ih =>
    simpa using (Travel.cross (.start p.finish) (L.reverse_switch sw)).join ih

end Links.Travel

namespace Contour
open Links

private lemma extendWord {P Q : R.Index → Prop} {E : R.Index → R.Index → Prop}
    (p : Separation.Packing.Word E P u v) (h : ∀ x, P x → Q x) :
    Separation.Packing.Word E Q u v :=
  ⟨h _ p.1, Relation.ReflTransGen.mono
    (fun x y e => ⟨h x e.1, e.2.1, h y e.2.2⟩) _ _ p.2⟩

/-- Keep both portions of a route at every visited column. This also
records the switching height at that visit. -/
lemma visits (p : D.links.Travel I u s v t r) :
    Separation.Packing.Word (D.bandGraph I).Adj
      (fun i => ∃ h a b, h ∈ I ∧ D.links.Travel I u s i h a ∧
        D.links.Travel I i h v t b ∧ a + b = r) u v := by
  induction p with
  | start hs => exact ⟨⟨s, 0, 0, hs, .start hs, .start hs, zero_add _⟩, .refl⟩
  | vertical _ ht ih =>
    refine extendWord ih ?_
    rintro j ⟨h, a, b, hh, p, q, rfl⟩
    exact ⟨h, a, _, hh, p, q.vertical ht, (add_assoc ..).symm⟩
  | @cross i j t r p sw ih =>
    have pref := extendWord (Q := fun z => ∃ h a b, h ∈ I ∧ D.links.Travel I u s z h a ∧
        D.links.Travel I z h j t b ∧ a + b = r) ih (by
      rintro z ⟨h, a, b, hh, p, q, he⟩
      exact ⟨h, a, b, hh, p, q.cross sw, he⟩)
    by_cases eq : i = j
    · subst j
      exact pref
    exact ⟨pref.1, pref.2.tail ⟨pref.finish, ⟨eq, t, p.finish, sw⟩,
      t, r, 0, p.finish, p.cross sw, .start p.finish, add_zero _⟩⟩

variable {a h B : ℝ} {C : Set R.Index}

/-- The data of a band of width at most a, together with its
source, reference height and distance cap. -/
structure Band (D : R.Contour) (I : Set ℝ) (u : R.Index) (h m a B : ℝ) : Prop where
  pos : 0 < a
  source : h ∈ I
  mid : m ∈ I
  width : ∀ t ∈ I, |m-t| ≤ a/2

/-- Midpoint distance from the chosen source, capped at B. -/
def radial (D : R.Contour) (I : Set ℝ) (u : R.Index) (h m B : ℝ) (i : R.Index) :=
  D.links.capped I u h B i m

namespace Band
private lemma reachable {W : Type*} {A : SimpleGraph W} {S : Set W} {x y : W}
    (p : Separation.Packing.Word A.Adj (· ∈ S) x y) (hx : x ∈ S) (hy : y ∈ S) :
    (A.induce S).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  obtain ⟨_, path⟩ := p
  induction path with
  | refl => exact .rfl
  | @tail a b _ step ih =>
    exact (ih step.1).trans (show (A.induce S).Adj ⟨a,step.1⟩ ⟨b,hy⟩ from step.2.1).reachable

private lemma short (hv : D.radial I u h m B v < t) (cap : t ≤ B) :
    ∃ r, D.links.Travel I u h v m r ∧ r < t := by
  unfold radial Links.capped at hv
  obtain ⟨r, er, hr⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) hv
  rcases er with rfl | p
  · exact (cap.not_gt hr).elim
  exact ⟨r,p,hr⟩

variable (F : D.Band I u h m a B)
include F

/-- Strict sublevels are connected in the graph of switches
*within the band*. -/
theorem low_connected (cap : t ≤ B) (high : a/2 < t) :
    ((D.bandGraph I).induce {i | D.radial I u h m B i < t}).Connected := by
  let S := {i | D.radial I u h m B i < t}
  have hu : u ∈ S := by
    refine lt_of_le_of_lt ((Travel.vertical (D := D.links) (a := u)
      (.start F.source) F.mid).bounds B) ?_
    linarith only [high, F.width h F.source]
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u,hu⟩, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨r, p, hr⟩ := short hv cap
  have walk : Separation.Packing.Word (D.bandGraph I).Adj (· ∈ S) u v := by
    refine extendWord (visits p) ?_
    rintro j ⟨s, a, b, _, q, r, eq⟩
    exact lt_of_le_of_lt ((q.vertical F.mid).bounds B) (by linarith only [eq, hr, r.height])
  exact reachable walk hu hv

/-- A switch costs at most a to reach and leave from the midpoints. -/
lemma adjacent (e : (D.bandGraph I).Adj i j) :
    D.radial I u h m B i ≤ D.radial I u h m B j + a := by
  obtain ⟨_, s, hs, sw⟩ := e
  have hi := abs_le.mp (capped_lip (D := D.links) (a := u) (h := h) (B := B)
    (i := i) hs F.mid)
  have hj := abs_le.mp (capped_lip (D := D.links) (a := u) (h := h) (B := B)
    (i := j) hs F.mid)
  rw [capped_switch sw] at hi
  unfold radial
  linarith only [hi.2, hj.1, F.width s hs]

end Band

/-- A column from which a short suffix reaches the specified midpoint. -/
def Nearby (D : R.Contour) (I : Set ℝ) (m a : ℝ) (x v : R.Index) :=
  ∃ s r, s ∈ I ∧ D.links.Travel I v s x m r ∧ r < 32*a

/-- Two suffixes can share a column, allowing a vertical transfer. -/
def Meet (D : R.Contour) (I : Set ℝ) (m a : ℝ) (x y : R.Index) :=
  ∃ v, D.Nearby I m a x v ∧ D.Nearby I m a y v

/-- An actual path from the portal midpoint to every point of the column. -/
def Covers (D : R.Contour) (I : Set ℝ) (m a : ℝ) (x y : R.Index) :=
  ∀ t ∈ I, ∃ r, D.links.Travel I x m y t r ∧ r ≤ 200*a

namespace Band
variable (F : D.Band I u h m a B)
include F

lemma cover (p : D.Meet I m a i j) : D.Covers I m a i j := by
  obtain ⟨v, ⟨s, r, hs, p, hp⟩, t, k, ht, q, hq⟩ := p
  intro z hz
  refine ⟨_, (((p.back.vertical ht).join q).vertical hz), ?_⟩
  have ht' := F.width t ht
  have hz' := F.width z hz
  rw [abs_sub_comm] at ht' hz'
  linarith only [hp, hq, ht', hz', F.width s hs, F.pos, abs_sub_le t m s]

/-- Three pairwise separated entrance midpoints would give three
disjoint interiors between the connected high and low sets. -/
theorem triple (cap : t + a ≤ B) (conn : ((D.bandGraph I).induce C).Connected)
    (high : ∀ i ∈ C, t ≤ D.radial I u h m B i) (x : Fin 3 → R.Index)
    (hx : ∀ i, x i ∈ C ∧ D.radial I u h m B (x i) < t + a)
    (sep : ∀ i j, i ≠ j → ¬ D.Meet I m a (x i) (x j)) : False := by
  have route (i : Fin 3) := short (hx i).2 cap
  by_cases small : t ≤ 30*a
  · have near (i : Fin 3) : D.Nearby I m a (x i) u := by
      obtain ⟨r,p,hp⟩ := route i
      exact ⟨h,r,F.source,p,by linarith only [small,hp,F.pos]⟩
    exact sep 0 1 (by decide) ⟨u,near 0,near 1⟩
  let L := {v | D.radial I u h m B v < t - 12*a}
  have inner : ((D.bandGraph I).induce L).Connected :=
    F.low_connected (by linarith only [cap,F.pos]) (by linarith only [small,F.pos])
  have start : u ∈ L := by
    change D.radial I u h m B u < t - 12*a
    refine lt_of_le_of_lt ((Travel.vertical (D := D.links) (a := u)
      (.start F.source) F.mid).bounds B) ?_
    linarith only [small, F.width h F.source, F.pos]
  have apart : Disjoint L C := by
    refine Set.disjoint_left.mpr fun v hv hc => ?_
    change D.radial I u h m B v < t - 12*a at hv
    linarith only [hv, high v hc, F.pos]
  have far : ¬ Touches (D.bandGraph I) L C := by
    rintro ⟨v, hv, w, hw, e⟩
    change D.radial I u h m B v < t - 12*a at hv
    linarith only [F.adjacent e.symm, high w hw, hv, F.pos]
  have connector (i : Fin 3) :
      ∃ S, Portal.Interior (D.bandGraph I) L C (D.Nearby I m a (x i)) S ∧
        Touches (D.bandGraph I) C S := by
    obtain ⟨r, p, hp⟩ := route i
    refine Portal.connector apart far (extendWord (visits p) ?_) start (hx i).1
    rintro v ⟨s, j, k, hs, q, path, eq⟩
    by_cases low : v ∈ L
    · exact .inl low
    change ¬ D.links.capped I u h B v m < t - 12*a at low
    exact .inr ⟨s, k, hs, path, by
      linarith only [eq, hp, low, (q.vertical F.mid).bounds B, F.width s hs, F.pos]⟩
  exact D.band_excluded I (Portal.minor inner conn apart
    (Q := fun i => D.Nearby I m a (x i)) connector
    fun i j ne v h₁ h₂ => sep i j ne ⟨v,h₁,h₂⟩)

end Band

/-- The entrances from the lower region to the selected set. -/
def entrances (D : R.Contour) (I : Set ℝ) (u : R.Index) (h m B t : ℝ)
    (C : Set R.Index) : Set R.Index :=
  {i | i ∈ C ∧ ∃ j, (D.bandGraph I).Adj i j ∧ D.radial I u h m B j < t}

private lemma flip (hij : ¬D.Meet I m a i j) : ¬D.Meet I m a j i := by
  rintro ⟨v,h,k⟩
  exact hij ⟨v,k,h⟩

namespace Band
variable (F : D.Band I u h m a B)
include F

lemma entrance_bounds (high : ∀ i ∈ C, t ≤ D.radial I u h m B i)
    (ent : j ∈ D.entrances I u h m B t C) :
    t ≤ D.radial I u h m B j ∧ D.radial I u h m B j < t + a := by
  obtain ⟨hc,i,e,hi⟩ := ent
  exact ⟨high j hc, (F.adjacent e).trans_lt (by linarith only [hi])⟩

/-- Two portals suffice. If the first one covers every entrance,
it can be used in both slots. No maximality assumption on C is needed. -/
theorem two_portals (cap : t + a ≤ B) (conn : ((D.bandGraph I).induce C).Connected)
    (high : ∀ i ∈ C, t ≤ D.radial I u h m B i)
    (exists_ent : (D.entrances I u h m B t C).Nonempty) :
    ∃ x ∈ D.entrances I u h m B t C, ∃ y ∈ D.entrances I u h m B t C,
      ∀ z ∈ D.entrances I u h m B t C, D.Covers I m a x z ∨ D.Covers I m a y z := by
  classical
  obtain ⟨x,hx⟩ := exists_ent
  refine ⟨x,hx,?_⟩
  by_cases one : ∀ z ∈ D.entrances I u h m B t C, D.Meet I m a x z
  · exact ⟨x,hx,fun z hz => .inl (F.cover (one z hz))⟩
  push Not at one
  obtain ⟨y,hy,hxy⟩ := one
  refine ⟨y,hy,?_⟩
  intro z hz
  by_cases hxz : D.Meet I m a x z
  · exact .inl (F.cover hxz)
  by_cases hyz : D.Meet I m a y z
  · exact .inr (F.cover hyz)
  let w : Fin 3 → R.Index := Fin.cases x (Fin.cases y (fun _ => z))
  exfalso
  refine F.triple cap conn high w ?_ ?_
  · intro i
    have hw : w i ∈ D.entrances I u h m B t C := by
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    exact ⟨hw.1, (F.entrance_bounds high hw).2⟩
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact hxy
    · exact hxz
    · exact flip hxy
    · exact (ne rfl).elim
    · exact hyz
    · exact flip hxz
    · exact flip hyz
    · exact (ne rfl).elim


/-- A high component in the source component has an entrance as soon
as the source is strictly below the threshold. Maximality is expressed
as closure under adjoining any high neighbor. -/
theorem entrance_exists (ht : a/2 < t) (high : ∀ i ∈ C, t ≤ D.radial I u h m B i)
    (closed : ∀ i ∈ C, ∀ j, (D.bandGraph I).Adj i j →
      t ≤ D.radial I u h m B j → j ∈ C)
    (hv : v ∈ C) (p : D.links.Travel I u h v s r) :
    (D.entrances I u h m B t C).Nonempty := by
  have outside : u ∉ C := by
    intro hu
    have lb := high u hu
    unfold radial at lb
    have ub := (Travel.vertical (D := D.links) (a := u) (.start F.source) F.mid).bounds B
    linarith only [lb, ub, ht, F.width h F.source]
  have path : Relation.ReflTransGen (D.bandGraph I).Adj u v :=
    Relation.ReflTransGen.mono (fun _ _ e => e.2.1) _ _ (visits p).2
  clear p
  induction path with
  | refl => exact (outside hv).elim
  | @tail i j _ e ih =>
    by_cases hi : i ∈ C
    · exact ih hi
    exact ⟨j, hv, i, e.symm, lt_of_not_ge (fun h => hi (closed j hv i e.symm h))⟩

#print axioms entrance_exists
#print axioms Links.Travel.finish
#print axioms Links.Travel.join
#print axioms Links.Travel.back
#print axioms extendWord
#print axioms visits
#print axioms reachable
#print axioms short
#print axioms low_connected
#print axioms adjacent
#print axioms cover
#print axioms triple
#print axioms flip
#print axioms entrance_bounds
#print axioms two_portals

end Band
end Contour
end GNRS.Column.Root
