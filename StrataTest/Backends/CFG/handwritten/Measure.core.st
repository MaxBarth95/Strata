program Core;

// Correct. Where the loop is not entered or ends, its measure may be negative.
procedure Up(n : int)
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    decreases int.sub(n, i)
  {
    i := int.add(i, 2);
  }
};

// Correct. Each loop has its own measure, and the `exit` leaves without a check that it decreased.
procedure Nested(n : int)
{
  var i : int;
  var j : int;
  i := 0;
  L: {
    while (int.lt(i, n))
      decreases int.sub(n, i)
    {
      j := i;
      while (int.gt(j, 0))
        decreases j
      {
        j := int.sub(j, 1);
      }
      if (i == 1) {
        i := 0;
        exit L;
      }
      i := int.add(i, 1);
    }
  }
};

// Wrong: the measure is -1 at the start of the last iteration.
procedure Inside(n : int)
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    decreases int.sub(int.sub(n, i), 2)
  {
    i := int.add(i, 1);
  }
};

// Wrong: nothing stops the loop before the measure is negative.
procedure Star(n : int)
{
  var i : int;
  i := 0;
  while *
    decreases int.sub(n, i)
  {
    i := int.add(i, 1);
  }
};

// Wrong: the measure does not decrease.
procedure Constant(n : int)
{
  var i : int;
  i := 0;
  while (int.lt(i, n))
    decreases n
  {
    i := int.add(i, 1);
  }
};
