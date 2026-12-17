program Core;

// Correct.
procedure Increment(inout g : int)
spec {
  ensures [incremented]: (g == int.add(old g, 1));
}
{
  g := int.add(g, 1);
};

// Wrong: g is unchanged.
procedure Unchanged(inout g : int)
spec {
  ensures [changed]: (g != old g);
}
{
  g := g;
};
