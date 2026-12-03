sig vertex {
	nextVertex: set vertex
}
one sig a {	elementA: set vertex	}
one sig b {	elementB: set vertex	}
fact {
	nextVertex= ~nextVertex
	all v:vertex |
		{v in a.elementA and  v not in b.elementB}
		or
		{v not in a.elementA and v in b.elementB}
	
	no v:vertex| v in v.nextVertex
	
	all v:vertex |
	{v in a.elementA implies v.nextVertex in b.elementB}
		and
	{v in b.elementB implies v.nextVertex in a.elementA}
}


run {} for exactly 10 vertex
