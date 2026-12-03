sig node {
	next: set node
}

fact {
	all k:node | {node-k} = k.next
}

run {} for 8

//do
//without cardinality
//bipartite graph
