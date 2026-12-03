sig node 
{
	left: lone node, 
	right: lone node,
	value: one val
}

sig val {}

fact 
{
	//values are equal to themselves
	all v:val 
	{
		isEq[v,v]
	}

	//values are either greater or less than each other
	all v1,v2:val
	{
		{isGrtr[v1,v2] iff isLess[v2,v1]}
		{isGrtr[v1,v2] implies not isGrtr[v2,v1]}
		{isEq[v1,v2] implies not{isGrtr[v1,v2] }} 
	}


}

pred isGrtr(v1,v2:val) {}

pred isEq(v1,v2:val) {}

pred isLess(v1,v2:val) {}
