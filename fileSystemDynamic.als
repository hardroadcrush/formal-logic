//adjacency list
//i.e. a list of lists

sig setOfMainNodes {
	contents: set mainNode+nullNode
}

sig possibleNode {}

sig mainNode extends possibleNode {
	root: one node+nullNode,
	hasNode: set node+nullNode,
	next: lone mainNode+ nullNode
}

sig node extends possibleNode {
	next: lone node+nullNode
}

sig nullNode extends possibleNode {} 

fact littleListProperties {

	//little lists end in null node 
	all k:mainNode | nullNode in k.hasNode
	
	//singly linked little lists
	all k:mainNode | k.hasNode in k.root.*next

	//acyclic
	all r: mainNode.hasNode | r not in r.^next

}

fact mainListProperties {
	//main list ends in null node
	nullNode in setOfMainNodes.contents
	
	//mainNodes are connected
	one m:setOfMainNodes.contents | all k:setOfMainNodes.contents | 
				m not in nullNode and  k in m.*next

	//mainNodes are acyclic
	no k:mainNode | k in k.^next

	//only show connected nodes
	all k:mainNode | k in setOfMainNodes.contents

}

run {} for exactly 1 setOfMainNodes

