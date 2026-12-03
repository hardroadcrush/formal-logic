sig vertex {}
sig g {
	e: vertex->vertex
}

fact {
	no v1,v2: g.e | v1 = v2
}
