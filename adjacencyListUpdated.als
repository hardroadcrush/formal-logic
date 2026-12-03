//Version 2 of adjacency list
//this differs from version 1 in that the nullNodes are different for every list ending
//shortcoming: the minimum model that should be allowed is 1mainNode and 2nullNodes
//but this model's min model is 1mainNode, 2nullNodes, 1lilNode

sig mainNode {
	nextMainNode: one mainNode+nullNode,
	root: lone lilNode+nullNode,
	haslilNodes: set lilNode+nullNode,
	hasnullNode: one nullNode
}
sig nullNode {}
sig lilNode {
	nextlilNode: one lilNode+nullNode
}

fact mainNodes{
	//connectedness
	one m:mainNode |all l:mainNode | l in m.*nextMainNode 
	//acyclic
	no m:mainNode  | m in m.^nextMainNode
	//hasNullNode
	//one n:nullNode | one m:mainNode |n in m.nextMainNode
	//maybe redundant due to nextMainNode



}

fact lilNodes {
	//all lilNodes are connected to root
	all k:mainNode | all r:k.haslilNodes | one p:k.root| 
				r in p.*nextlilNode
	//acyclic
	all k:mainNode | no p:k.haslilNodes | p in p.^nextlilNode

	//only in one link list a lilNode can be
	all k:lilNode | one r: mainNode | k in r.haslilNodes

	//all lilNodes are in the mainNodes' haslilNodes field
	//all lilNodes in haslilNodes' field are in root node's connection
	all k:mainNode | one p:k.root | 
			all j: lilNode | j in p.*nextlilNode iff j in k.haslilNodes

	//all haslilNodes are lilNodes
	all k:mainNode | all r:k.haslilNodes | r in lilNode


	//all nullNodes ending the linked lists are in the hasnullNode field
	
	all k:mainNode | one r:nullNode | one p:k.root | 
			r in p.*nextlilNode && r in k.hasnullNode

	//nullNode is connected to only one other node
	one n:nullNode | one p :mainNode |  all r:lilNode |
			n in p.nextMainNode &&
		n not in r.nextlilNode &&   n not in mainNode.root

	//nullNode is present in only one link list
	all n:nullNode | all k:lilNode |
		(n in k.nextlilNode) implies 
			(n not in {lilNode-k}.nextlilNode)   

	//only one mainNode has a nullNode
	all k:nullNode | lone r:mainNode | k in r.hasnullNode 

	all k:nullNode | one r:mainNode | 
			k in r.nextMainNode or k in r.hasnullNode 

//		all k:nullNode | some r:mainNode |  
	//		k in r.nextMainNode or k in r.hasnullNode
	//doesn't work for some reason

//	#nullNode = #{mainNode+1}

	//root of a mainNode cannot be the nullNode at end of mainNode list
	all k:nullNode | all r:mainNode | 
		k in r.nextMainNode implies k not in mainNode.hasnullNode

}









