//adjacency list
//i.e. a list of lists

one sig setOfMainNodes {
	contents: set mainNode+nullNode
}

sig possibleNode {}

sig mainNode extends possibleNode {
	root: one node+nullNode,
	hasNode: set node+nullNode,
	next: one mainNode+nullNode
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

	//hacks
	all k:mainNode | k in setOfMainNodes.contents
//	all k:possibleNode | some r:mainNode | 
	//		k in r.root.*next and k not	in {mainNode -r}.root.*next
	all k:node | all p:mainNode | 
		k in p.hasNode implies
			k not in {mainNode-p}.hasNode 

	all k:mainNode.root | some j:mainNode| k in j.hasNode

	all k:mainNode | k.root in k.hasNode 
	all k:mainNode | k.hasNode in k.root.*next
	all k:mainNode | some y:k.root | all r: y.^next| 
				r in k.hasNode
}

fact {
	//only the pieces exist
	possibleNode = nullNode+mainNode+node

}

pred abracadabra {}

run abracadabra  for 1 setOfMainNodes, exactly 7 possibleNode , 5 node

