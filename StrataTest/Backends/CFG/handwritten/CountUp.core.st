program Core;

// Correct. Needs the loop invariant y <= n, which is not given here.
procedure CountUp(n : int, out y : int)
spec {
  requires int.ge(n, 0);
  ensures [reached]: (y == n);
}
{
  y := 0;
  while (int.lt(y, n))
  {
    y := int.add(y, 1);
  }
};
