sig vertex {
	nextVertex: set vertex 
}
one sig a {
	elementA: set vertex
}
one sig b {
	elementB: set vertex
}


fact {
	//no self loop
	no v:vertex | v in v.nextVertex

	//every vertex is either type a or type b exclusively
	all v:vertex 
	{
		{v in a.elementA and v not in b.elementB}
			or
		{v in b.elementB and v not in a.elementA}
	}

	//edges are bidirectional
	nextVertex= ~nextVertex

	//every vertex' connected vertices are of 
	//the other type
	/*sidenote: why doesn't it allow me to select
	  element from set nextNode? */
	all v:vertex
	{
		v in a.elementA iff v.nextVertex in b.elementB
	}

	//all vertexes are connected to every other 
	//vertex in the other type set
	all v:vertex 
	{
		{v in a.elementA iff v.nextVertex = b.elementB}
			and
		{v in b.elementB iff v.nextVertex = a.elementA}
	}

}

run {} for exactly 10 vertex
